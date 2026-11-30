#!/usr/bin/env bash
# snapshot the new Lean files + SHA256SUMS; extract #print / #check outputs of the final pass into logs/prints_<file>.txt
R=/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1; W=/home/claude/s1spec/writeup/lean_wp/WP23b_S
FILES="NumD1L2Basis NumD1L2Comps NumD1L2 NumD1L2Link DivAlg2 PW2Q PW2W Asm2Stmt Asm2Main PW2Spec"
mkdir -p $W/snap; rm -f $W/snap/SHA256SUMS
for f in $FILES; do cp $R/$f.lean $W/snap/$f.lean; (cd $W/snap && sha256sum $f.lean >> SHA256SUMS); done
for f in Asm2Stmt Asm2Main PW2Spec NumD1L2Link; do
  awk '/^token scan:/{p=1;next} /^== CWFlow/{p=0} p' $W/logs/raw_${f}_F.log > $W/logs/prints_${f}.txt
done
(cd $W && sha256sum tools/*.py tools/*.sh out/*.json logs/gen_*.json > SHA256SUMS)
wc -l $W/logs/prints_*.txt; cat $W/snap/SHA256SUMS
