cd /tmp/claude-1000/s/232534144914/scratchpad/ic2/scripts
for c in "f3cmp.py" "f3orig_t.py" "f3.py mod" "f3.py ff" "theta.py" "e02.py gard" "nl0.py lin" "proflink.py" "negtest.py" "litcheck.py" "s1link.py"; do echo "### $c $(date +%T)"; /usr/bin/time -f 'rss %M kB %e s' nice -n 19 python3 -I -B $c 2>&1 | tail -4 | cut -c1-400; done; echo ALLDONE
