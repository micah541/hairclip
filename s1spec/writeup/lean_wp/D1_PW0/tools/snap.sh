#!/usr/bin/env bash
# snapshot of the D1_PW0 Lean files + SHA256SUMS
H=/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip; W=/home/claude/s1spec/writeup/lean_wp/D1_PW0
mkdir -p $W/snap/SAD1 $W/snap/SAProof
cp $H/SAProof/LemmaLPw.lean $W/snap/SAProof/
for f in PW0Gen PW0Coef PW0Base PW0Num PW0Ytil PW0Ramp PW0Pt PW0Int PW0Piece PW0PieceR PW0Rate PW0Rate2 PW0Split PW0Final; do cp $H/SAD1/$f.lean $W/snap/SAD1/; done
cd $W/snap && sha256sum SAProof/*.lean SAD1/*.lean > SHA256SUMS && cat SHA256SUMS
