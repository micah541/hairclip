"""fork M: generate SAD1/PW2Rate.lean from PW1Rate.lean (rate_pt/mid/out at index 2, rate0_piece generalised to index k) +
the hand-written tail tools/m_rate_tail.lean (BR_cont, rate_ramp2, rate_rampLow)."""
H = '/mnt/c/Users/micahw/agents/lean/CWFlow/CWFlow/Hairclip/SAD1/'; W = '/home/claude/s1spec/writeup/lean_wp/D1_L2/tools/'
s = open(H + 'PW1Rate.lean').read()
body = s[s.index('/-- **The pointwise'):s.index('/-- info:')]
body = body[:body.index('theorem Fq11_cont')] + '\nend Fixed\n'
for a, b in [('fK1', 'fK2'), ('cont_fK1', 'cont_fK2'), ('rate_pt1', 'rate_pt2'), ('rate_mid1', 'rate_mid2'), ('rate_out1', 'rate_out2'),
             ("fT B τ' τ 1", "fT B τ' τ 2"), ("fW B τ' τ 1", "fW B τ' τ 2"), ("zJ B τ' τ 1 s", "zJ B τ' τ 2 s"), ('YC1', 'YC2'), ('cont_fT h hlt hτ 1', 'cont_fT h hlt hτ 2'), ('cont_fW h hlt hτ 1', 'cont_fW h hlt hτ 2'), ('cz h hlt hτ 1', 'cz h hlt hτ 2'),
             ('(index 1)', '(index 2)'), ('level 1', 'level 2')]:
    body = body.replace(a, b)
body = body.replace('theorem rate0_piece {p q YC0 ya G : ℝ}', 'theorem rateLow_piece (k : ℕ) {p q YC0 ya G : ℝ}')
i = body.index('theorem rateLow_piece'); j = body.index('/-- **Rate domination on `O`**')
seg = body[i:j]
for a, b in [("fT B τ' τ 0", "fT B τ' τ k"), ("fW B τ' τ 0", "fW B τ' τ k"), ("zJ B τ' τ 0 s", "zJ B τ' τ k s"),
             ('cont_fT h hlt hτ 0', 'cont_fT h hlt hτ k'), ('cont_fW h hlt hτ 0', 'cont_fW h hlt hτ k')]:
    seg = seg.replace(a, b)
body = body[:i] + seg + body[j:]
body = body.replace('**Coupling domination (index 0) on a piece above', '**Coupling domination (index `k`) on a piece above')
head = open(W + 'm_rate_head.lean').read()
open(H + 'PW2Rate.lean', 'w').write(head + body + open(W + 'm_rate_tail.lean').read()); print('ok')
