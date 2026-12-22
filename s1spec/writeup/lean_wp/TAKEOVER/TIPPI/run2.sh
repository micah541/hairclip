/mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/Hairclip/Main/StatementPi.lean 4000 > raw_StatementPi.log 2>&1
grep -q "rc=0" raw_StatementPi.log && /mnt/c/Users/micahw/hc_tools/lq_hc.sh CWFlow/HairclipMainPi.lean 6000 > raw_HairclipMainPi.log 2>&1
