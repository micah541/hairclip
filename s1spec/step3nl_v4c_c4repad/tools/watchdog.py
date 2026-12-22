"""watchdog: python3 -I tools/watchdog.py <logfile> <pidfile> -- cmd...   kills the process group if total RSS > 800 MB (0.25 s polling).
Writes '<rc> <peak_MB> <wall_s>' as last line of the log."""
import sys, os, time, subprocess, signal
log, pidf = sys.argv[1], sys.argv[2]; cmd = sys.argv[sys.argv.index('--') + 1:]
LIM = 800 * 1024 * 1024
def tree_rss(root):
    tot = 0; kids = {root}
    try:
        for d in os.listdir('/proc'):
            if not d.isdigit(): continue
            try:
                st = open(f'/proc/{d}/stat').read().rsplit(')', 1)[1].split()
                if int(st[2]) in kids or int(d) == root: kids.add(int(d))
            except Exception: pass
        for k in kids:
            try:
                for line in open(f'/proc/{k}/status'):
                    if line.startswith('VmRSS:'): tot += int(line.split()[1]) * 1024
            except Exception: pass
    except Exception: pass
    return tot
with open(log, 'w') as lf:
    t0 = time.time()
    p = subprocess.Popen(['nice', '-n', '19'] + cmd, stdout=lf, stderr=subprocess.STDOUT, start_new_session=True)
    open(pidf, 'w').write(str(p.pid))
    peak = 0; killed = False
    while p.poll() is None:
        r = tree_rss(p.pid); peak = max(peak, r)
        if r > LIM:
            os.killpg(p.pid, signal.SIGKILL); killed = True; break
        time.sleep(0.25)
    rc = p.wait()
    lf.write(f"\nWATCHDOG rc={rc} killed={killed} peak_MB={peak/2**20:.1f} wall_s={time.time()-t0:.1f}\n")
