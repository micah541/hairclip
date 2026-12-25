# negative tests: altered copies of the Lean data in a scratch directory; cert_lean.py must report a failure.  usage: neg.sh scratchdir
W=$1; H=$(cd "$(dirname "$0")" && pwd); L=/mnt/c/Users/micahw/hairclip/lean/CWFlow/Hairclip/P2K
run(){ sed "s#$L/#$W/lean/#" "$H/leandata.py" > $W/s/leandata.py; sed "s#sys.path\[:0\]=\[#sys.path[:0]=['$W/s',#" "$H/cert_lean.py" > $W/s/cl.py; rm -f $W/o.jsonl; touch $W/o.jsonl; echo "== $1"; nice -n 19 python3 -I $W/s/cl.py $W/o.jsonl $2 $2 2>&1 | tail -1; }
fresh(){ rm -rf $W/lean $W/s; mkdir -p $W/lean $W/s; cp $L/T??.lean $L/Pieces.lean $L/Defs.lean $W/lean/; }
fresh; run "unchanged, slab 67" 67
fresh; python3 -I - $W/lean/Pieces.lean <<'P'
import re,sys; f=sys.argv[1]; s=open(f).read(); s,n=re.subn(r'⟨67, (-?\d+), (-?\d+), (\d+), (\d+), (\d+)⟩',lambda m:'⟨67, %s, %s, %s, %s, %d⟩'%(m[1],m[2],m[3],m[4],int(m[5])//2),s); print('beta halved in',n,'pieces'); open(f,'w').write(s)
P
run "beta/2, slab 67" 67
fresh; python3 -I - $W/lean/Pieces.lean <<'P'
import re,sys; f=sys.argv[1]; s=open(f).read(); s,n=re.subn(r'⟨67, (-?\d+), (-?\d+), (\d+), (\d+), (\d+)⟩',lambda m:'⟨67, %s, %s, 11, 0, %s⟩'%(m[1],m[2],m[5]) if 0 else '⟨67, %s, %s, 0, %s, %s⟩'%(m[1],m[2],m[4],m[5]),s); print('table 0 in',n,'pieces'); open(f,'w').write(s)
P
run "wrong table, slab 67" 67
