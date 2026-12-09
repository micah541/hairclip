"""RSS watchdog: run argv as a child (nice 19 applied by caller), poll VmRSS of the child's whole process tree every 2 s,
kill the tree if total RSS > LIMIT_MB (default 800). Writes peak RSS (MB) and exit info to <statfile> (JSON). No ulimit -v.
usage: python3 -I rsswatch.py <statfile> <limit_mb> -- cmd ..."""
import sys, os, json, time, signal, subprocess
stat = sys.argv[1]; lim = float(sys.argv[2]); cmd = sys.argv[sys.argv.index('--') + 1:]
p = subprocess.Popen(cmd, start_new_session=True)
def tree(pid):
    out = {pid}; ch = True
    while ch:
        ch = False
        for d in os.listdir('/proc'):
            if d.isdigit():
                try:
                    pp = int(open(f'/proc/{d}/stat').read().rsplit(')', 1)[1].split()[1])
                except Exception: continue
                if pp in out and int(d) not in out: out.add(int(d)); ch = True
    return out
def rss(pids):
    t = 0
    for q in pids:
        try:
            for line in open(f'/proc/{q}/status'):
                if line.startswith('VmRSS:'): t += int(line.split()[1])
        except Exception: pass
    return t / 1024
peak = 0.0; killed = False; t0 = time.time()
while p.poll() is None:
    r = rss(tree(p.pid)); peak = max(peak, r)
    if r > lim:
        os.killpg(p.pid, signal.SIGKILL); killed = True; p.wait(); break
    time.sleep(0.5)
json.dump(dict(cmd=cmd, rc=p.returncode, killed_rss_over_limit=killed, limit_MB=lim, peak_rss_MB_polled=round(peak, 1), wall_s=round(time.time() - t0, 1)), open(stat, 'w'), indent=1)
sys.exit(p.returncode if not killed else 99)
