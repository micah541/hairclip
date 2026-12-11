#!/usr/bin/env python3
"""watchdog: run a command at nice 19, poll RSS (process tree) every 0.5 s, kill if > LIMIT MB. Usage: wd.py LIMIT_MB logfile -- cmd..."""
import sys, subprocess, time, os, signal
lim = int(sys.argv[1]); log = sys.argv[2]; cmd = sys.argv[sys.argv.index('--') + 1:]
def rss(pid):
    tot = 0
    try:
        kids = subprocess.run(['pgrep', '-P', str(pid)], capture_output=True, text=True).stdout.split()
    except Exception: kids = []
    for p in [str(pid)] + kids:
        try:
            for ln in open('/proc/%s/status' % p):
                if ln.startswith('VmRSS:'): tot += int(ln.split()[1])
        except Exception: pass
    return tot // 1024
t0 = time.time(); peak = 0
with open(log, 'w') as f:
    pr = subprocess.Popen(['nice', '-n', '19'] + cmd, stdout=f, stderr=subprocess.STDOUT, env=dict(os.environ, PYTHONHASHSEED='0'))
    while pr.poll() is None:
        r = rss(pr.pid); peak = max(peak, r)
        if r > lim:
            pr.kill(); f.write('\nWATCHDOG KILL rss %d MB\n' % r); break
        time.sleep(0.5)
    rc = pr.wait()
    f.write('\n[wd] rc=%s wall=%.1f s peak_rss=%d MB\n' % (rc, time.time() - t0, peak))
print('rc', rc, 'wall %.1f' % (time.time() - t0), 'peak', peak)
