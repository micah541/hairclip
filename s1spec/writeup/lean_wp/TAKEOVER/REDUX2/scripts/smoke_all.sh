. /mnt/c/Users/micahw/hairclip/s1spec/writeup/lean_wp/TAKEOVER/REDUX2/scripts/env.sh; cd $T
ONLY="IR_B0 IR_B1 ZA_B1 ZB_B1" NS=60 timeout 3000 nice -n 19 ~/venv/bin/python3 -I -B REDUX2/scripts/sweep_smoke.py NumEIT > REDUX2/out/smoke_B.log 2>&1
for g in "NumE0T" "NumModFFR" "FluxShellNum" "ChartNum" "DProfFactsC DProfFacts" "ArmEndS ArmRampS ArmCoreS GS2Cells GS2Sups" "NumFab NumRamp0 NumRamp1 NumRampAux NumZone NumOuter NumOuter0 NumOuter1 NumSliver NumForc NumUprof" "NumFabL2 NumRamp2 NumRampAux2 NumZone2 NumOuter2" "QLinkLR" "QLinkOuter"; do
 echo "== $g"; timeout 3000 nice -n 19 ~/venv/bin/python3 -I -B REDUX2/scripts/sweep_smoke.py $g 2>&1; done > REDUX2/out/smoke_all.log 2>&1; echo done >> REDUX2/out/smoke_all.log
