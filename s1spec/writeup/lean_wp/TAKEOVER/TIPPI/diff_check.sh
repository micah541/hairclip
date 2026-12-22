#!/usr/bin/env bash
# text checks: conclusions of hairclip_blowupC / hairclip_blowupPi, and tip-0 vs tip-pi definitions
L=/mnt/c/Users/micahw/hairclip/lean/CWFlow
thm(){ awk -v n="theorem $2 " 'index($0,n)==1{p=1} p{print} p&&/T pstar :=/{exit}' $1 | sed 's/ := by$/ :=/'; }
con(){ thm $1 $2 | awk '/^    ∃ b2/{p=1} p'; }
echo "== conclusion C vs Pi (empty = identical)"; diff <(con $L/HairclipMainC.lean hairclip_blowupC) <(con $L/HairclipMainPi.lean hairclip_blowupPi) && echo "IDENTICAL, $(con $L/HairclipMainPi.lean hairclip_blowupPi | wc -l) lines"
echo "== conclusion hairclip_blowup vs Pi_gen"; diff <(con $L/HairclipMain.lean hairclip_blowup) <(con $L/HairclipMainPi.lean hairclip_blowupPi_gen) && echo IDENTICAL
echo "== full statement C vs Pi"; diff <(thm $L/HairclipMainC.lean hairclip_blowupC) <(thm $L/HairclipMainPi.lean hairclip_blowupPi)
def(){ awk -v n="def $2 " 'index($0,n)==1{p=1} p&&/^$/{exit} p{print}' $1; }
echo "== Step4HandOff vs Step4HandOffPi"; diff <(def $L/Hairclip/Main/Statement.lean Step4HandOff) <(def $L/Hairclip/Main/StatementPi.lean Step4HandOffPi)
st(){ awk -v n="structure $2 " 'index($0,n)==1{p=1} p&&/^$/{exit} p{print}' $1; }
echo "== Cert4_Step4Handoff vs Pi"; diff <(st $L/HairclipMain.lean Cert4_Step4Handoff) <(st $L/HairclipMainPi.lean Cert4_Step4HandoffPi)
