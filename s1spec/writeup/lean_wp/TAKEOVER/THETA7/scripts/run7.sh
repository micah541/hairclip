cd "$(dirname "$0")"
nice -n 19 python3 -I solve7.py > ../out/solve7.log 2>&1 || { echo STOP; exit 1; }
nice -n 19 python3 -I cert7.py run1 > ../out/cert7_run1.log 2>&1 || { echo STOP; exit 1; }
echo RUN1
nice -n 19 python3 -I cert7.py run2 > ../out/cert7_run2.log 2>&1
nice -n 19 python3 -I cert7.py neg neg > ../out/cert7_neg.log 2>&1
echo ALLOK
