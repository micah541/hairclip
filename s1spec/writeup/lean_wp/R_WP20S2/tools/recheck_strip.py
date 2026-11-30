"""R_WP20S2 recheck 3: the profile-free strip fields of NumE0T.strip, by mpmath (50 digits) [float, not arb]:
 Lean form  rho/W <= RW,  sqrt(rho/W) <= SRW,  int rho <= IR,  int rho^2/W <= IRW^2  on [xChi0, xChi1] for sigma_tip in [-2.25, -2.249];
 and K_W = 2323000 >= sup_strip 1/W (the reading 'W >= 1/K_W' behind the script's RW = sup rho * K_W)."""
import mpmath as mp
mp.mp.dps = 50
phi = lambda x: (1 + x * x) ** (mp.mpf(2) / 3) / 4
dphi = lambda x: x / 3 * (1 + x * x) ** (-mp.mpf(1) / 3)
S7 = lambda t: 0 if t <= 0 else (1 if t >= 1 else t**4 * (35 - 84 * t + 70 * t**2 - 20 * t**3))
dpsi = lambda x: (1 - S7((x - mp.mpf('30.25')) / 8)) * 4 * x / (1 + x * x) + S7((x - mp.mpf('30.25')) / 8) * dphi(x)
psi = lambda x: 2 * mp.log(1 + mp.mpf('30.25') ** 2) + mp.quad(dpsi, [mp.mpf('30.25'), x]) if x > 30.25 else 2 * mp.log(1 + x * x)
rho = lambda x: mp.exp(-phi(x)); W = lambda x: mp.exp(-psi(x))
lit = dict(IR=mp.mpf('1.8382831517506494e-11'), IRW=mp.mpf('2.127138390249962e-08'), RW=mp.mpf('4.70033818538616e-05'), SRW=mp.mpf('0.004429195966229546'))
print('1/W(34.25) =', mp.nstr(1 / W(mp.mpf('34.25')), 12), ' K_W = 2323000  ratio', mp.nstr(2323000 * W(mp.mpf('34.25')), 8))
for st in ('-2.25', '-2.2490776515', '-2.249'):
    x0 = 29 - mp.mpf(st); x1 = 32 - mp.mpf(st)
    r0 = rho(x0) / W(x0)                       # rho/W is decreasing on the strip
    mono = all(rho(x0 + (x1 - x0) * i / 60) / W(x0 + (x1 - x0) * i / 60) >= rho(x0 + (x1 - x0) * (i + 1) / 60) / W(x0 + (x1 - x0) * (i + 1) / 60) for i in range(60))
    IRv = mp.quad(rho, mp.linspace(x0, x1, 13)); IRWv = mp.quad(lambda x: rho(x) ** 2 / W(x), mp.linspace(x0, x1, 13))
    print(f'sigma_tip {st}: sup rho/W = {mp.nstr(r0, 10)} (decreasing: {mono})  /RW = {mp.nstr(r0 / lit["RW"], 6)};  sqrt/SRW = {mp.nstr(mp.sqrt(r0) / lit["SRW"], 8)};'
          f'  IR ratio {mp.nstr(IRv / lit["IR"], 8)};  IRW^2 ratio {mp.nstr(IRWv / lit["IRW"] ** 2, 8)}')
