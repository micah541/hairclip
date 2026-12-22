"""run a command under nice 19; poll RSS (incl. children) every 0.5 s; kill if > LIMIT_MB (default 800)."""
import subprocess, sys, time, os, signal
LIM = int(os.environ.get('LIMIT_MB', '800'))
def rss_tree(pid):
    tot = 0; pids = [pid]
    try:
        out = subprocess.run(['ps', '-o', 'pid=,ppid=,rss=', '-e'], capture_output=True, text=True).stdout.split('\n')
        rows = [tuple(map(int, l.split())) for l in out if l.strip()]
        ch = {}
        for p, pp, r in rows: ch.setdefault(pp, []).append(p)
        rs = {p: r for p, pp, r in rows}
        st = [pid]
        while st:
            p = st.pop(); tot += rs.get(p, 0); st += ch.get(p, [])
    except Exception: pass
    return tot // 1024
p = subprocess.Popen(['nice', '-n', '19'] + sys.argv[1:])
peak = 0
while p.poll() is None:
    m = rss_tree(p.pid); peak = max(peak, m)
    if m > LIM:
        os.kill(p.pid, signal.SIGKILL); print(f'WATCHDOG: killed at {m} MB', file=sys.stderr); sys.exit(99)
    time.sleep(0.5)
print(f'WATCHDOG: rc={p.returncode} peak_rss_mb={peak}', file=sys.stderr)
sys.exit(p.returncode)
