"""Unit tests for numerics_table.py (python3 test_numerics_table.py, or numerics_table.py --selftest)."""
import json, os, sys, tempfile, unittest
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numerics_table as n


def chk(body, decl, leanfile=None, field=None):
    return n.check_tag_text(body, decl, leanfile, field)


class Synthetic(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.old = n.ROOT
        n.ROOT = self.tmp
        json.dump({'a': {'1.5e-4': {'sup': 2.14039e-07}}, 'iv': [{'arb': '[1.5 +/- 0.25]', 'double': 1.5}],
                   'lo': [{'arb': '[2.0 +/- 0.5]', 'bound': 'lo'}], 'tri': {'c': 1, 'd': 2.5, 'e': 3.25},
                   'constants': {'K': {'dir': 'up', 'raw': 0.5, 'value': 0.5000000000000001}}},
                  open(os.path.join(self.tmp, 'c.json'), 'w'))
        open(os.path.join(self.tmp, 't.txt'), 'w').write('hdr\nD in [2.5, 2.75]\nEND\n')

    def tearDown(self):
        n.ROOT = self.old

    def test_greedy_key_with_dots(self):
        r = chk('file=c.json key=a.1.5e-4.sup raw=2.14039e-07 lit=1e-6 dir=up kind=c', 'F : x ≤ 1e-6')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])

    def test_upper_ok_and_fail(self):
        self.assertEqual(chk('file=c.json key=tri.d raw=2.5 lit=2.5 dir=up kind=c', 'F : x ≤ 2.5')[0]['status'], 'OK')
        r = chk('file=c.json key=tri.d raw=2.5 lit=2.4 dir=up kind=c', 'F : x ≤ 2.4')[0]
        self.assertEqual(r['status'], 'FAIL')

    def test_lower_direction(self):
        self.assertEqual(chk('file=c.json key=tri.d raw=2.5 lit=2.4 dir=down kind=c', 'F : (2.4 : ℝ) ≤ x')[0]['status'], 'OK')
        self.assertEqual(chk('file=c.json key=tri.d raw=2.5 lit=2.6 dir=down kind=c', 'F : (2.6 : ℝ) ≤ x')[0]['status'], 'FAIL')

    def test_interval_safe_endpoint(self):  # [1.5 +/- .25]: hi = 1.75
        self.assertEqual(chk('file=c.json key=iv.0 raw=1.5 lit=1.75 dir=up kind=c', 'F : x ≤ 1.75')[0]['status'], 'OK')
        self.assertEqual(chk('file=c.json key=iv.0 raw=1.5 lit=1.6 dir=up kind=c', 'F : x ≤ 1.6')[0]['status'], 'FAIL')
        self.assertEqual(chk('file=c.json key=iv[0] raw=1.5 lit=1.25 dir=down kind=c', 'F : (1.25:ℝ) ≤ x')[0]['status'], 'OK')

    def test_certificate_bound_direction_conflict(self):
        r = chk('file=c.json key=lo.0 raw=2.0 lit=1.0 dir=up kind=c', 'F : x ≤ 1.0')[0]
        self.assertEqual(r['status'], 'FAIL')
        self.assertIn('certificate dir', r['msg'])

    def test_tuple(self):
        r = chk('file=c.json key=tri.{c,d,e} raw=(1,2.5,3.25) lit=(1,2.6,3.25) dir=up kind=c',
                'F : Q (1) 1 2.6 3.25')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])
        r = chk('file=c.json key=tri.{c,d,e} raw=(1,2.5,3.25) lit=(1,2.6,3.0) dir=up kind=c',
                'F : Q 1 2.6 3.0')[0]
        self.assertEqual(r['status'], 'FAIL')

    def test_lit_must_occur_in_declaration(self):
        r = chk('file=c.json key=tri.d raw=2.5 lit=2.7 dir=up kind=c', 'F : x ≤ 2.6')[0]
        self.assertEqual(r['status'], 'FAIL')

    def test_recorded_raw_must_match_certificate(self):
        r = chk('file=c.json key=tri.d raw=2.0 lit=2.6 dir=up kind=c', 'F : x ≤ 2.6')[0]
        self.assertEqual(r['status'], 'FAIL')

    def test_regex_key_text_file(self):
        r = chk('file=t.txt key="re:D in \\[[^,]*, ([^\\]]*)\\]" raw=2.75 lit=2.8 dir=up kind=c', 'F : S.D ≤ 2.8')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])
        r = chk('file=t.txt key="-re:D in \\[([^,]*)," raw=-2.5 lit=-2.6 dir=down kind=c', 'F : (-2.6:ℝ) ≤ x')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])

    def test_missing_file_unreadable(self):
        self.assertEqual(chk('file=nope.json key=a raw=1 lit=1 dir=up kind=c', 'F : x ≤ 1')[0]['status'], 'UNREADABLE')
        self.assertEqual(chk('file=c.json key=zzz raw=1 lit=1 dir=up kind=c', 'F : x ≤ 1')[0]['status'], 'UNREADABLE')

    def test_legacy_inference(self):
        r = chk('c.json key=tri.d value=2.6 kind=c', 'F : x ≤ 2.6')[0]
        self.assertEqual((r['status'], r['dir']), ('OK', 'up'))
        self.assertTrue(r['legacy'])
        r = chk('c.json key=tri.d value=2.4 kind=c', 'F : (2.4 : ℝ) ≤ x')[0]
        self.assertEqual((r['status'], r['dir']), ('OK', 'down'))
        r = chk('c.json key=tri.d value=2.4 kind=c', 'F : x ≤ 2.4')[0]
        self.assertEqual(r['status'], 'FAIL')

    def test_composite_direction_not_guessed(self):
        r = chk('c.json key=tri.d value=2.5 kind=a', 'T : (1.27 : ℝ) * 2.5 ≤ 3.5')[0]
        self.assertEqual(r['status'], 'UNREADABLE')

    def test_prose_tag_ignored(self):
        self.assertEqual(n.parse_tag('<file under /home/claude> key=<json key path> value=<x>')[0], [])


class ExactDoubleAndDefs(unittest.TestCase):
    """RC1 S-2 (exact binary doubles) and E-3 (literal in a separate def)."""
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.old = n.ROOT
        n.ROOT = self.tmp
        # 0.1 is the double 0.1000000000000000055511151231257827...; 2.14039e-07 text is BELOW its double here
        json.dump({'x': 0.1, 'y': 2.14039e-07, 'env': {'S': '0.0153'},
                   'sup': {'[0,1]': {'-m': -0.5, 'e': 1.5}, '[1,2]': {'-m': -0.25, 'e': 2.5}}, 'k': 0.5},
                  open(os.path.join(self.tmp, 'c.json'), 'w'))
        d = os.path.join(self.tmp, 'lean'); os.makedirs(d)
        self.lf = os.path.join(d, 'N.lean')
        open(self.lf, 'w').write('def eiC : EIC where\n  FA := 0.6  -- FA\n  FB := 0.7000000000000001\n')
        n._defcache.clear()

    def tearDown(self):
        n.ROOT = self.old
        n._defcache.clear()

    def test_subulp_below_double_fails(self):
        # 0.1 as text is below the double 0.1000000000000000055...: up-bound lit 0.1 must FAIL (text compare said OK)
        r = chk('file=c.json key=x raw=0.1 lit=0.1 dir=up kind=c', 'F : x ≤ 0.1')[0]
        self.assertEqual(r['status'], 'FAIL', r['msg'])
        # outward next decimal digits OK
        r = chk('file=c.json key=x raw=0.1 lit=0.10000000000000002 dir=up kind=c', 'F : x ≤ 0.10000000000000002')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])
        # lower bound with the same text is safe
        r = chk('file=c.json key=x raw=0.1 lit=0.1 dir=down kind=c', 'F : (0.1:ℝ) ≤ x')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])

    def test_s2_case_abar(self):  # shape of RC1 S-2: 2.14039e-07 (double) vs lit 2.14039e-7 (same text)
        v = n.ExactFr('2.14039e-07')
        self.assertNotEqual(v, n.Fr('2.14039e-7'))
        up = chk('file=c.json key=y raw=2.14039e-07 lit=2.14039e-7 dir=up kind=c', 'F : x ≤ 2.14039e-7')[0]
        self.assertEqual(up['status'], 'FAIL' if v > n.Fr('2.14039e-7') else 'OK')
        self.assertEqual(chk('file=c.json key=y raw=2.14039e-07 lit=2.1403900000000003e-7 dir=up kind=c',
                             'F : x ≤ 2.1403900000000003e-7')[0]['status'], 'OK')

    def test_literal_through_def(self):
        t = 'file=c.json key=k raw=0.5 lit=%s dir=up kind=c'
        decl = 'FA : f x ≤ C.FA'
        self.assertEqual(chk(t % '0.6', decl, self.lf, 'FA')[0]['status'], 'OK')
        r = chk(t % '0.8', decl, self.lf, 'FA')[0]          # not the def's literal
        self.assertEqual(r['status'], 'FAIL'); self.assertIn('does not occur', r['msg'])
        r = chk('file=c.json key=k raw=0.5 lit=0.7000000000000001 dir=up kind=c', decl, self.lf, 'FA')[0]
        self.assertEqual(r['status'], 'FAIL')                # FB's literal, but the declaration does not use C.FB
        r = chk('file=c.json key=k raw=0.5 lit=0.7000000000000001 dir=up kind=c', 'FA : f x ≤ C.FB', self.lf, 'FA')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])
        # literal found in the def but on the wrong side of the certificate: the value check still fails
        r = chk('file=c.json key=k raw=0.5 lit=0.6 dir=down kind=c', decl, self.lf, 'FA')[0]
        self.assertEqual(r['status'], 'FAIL'); self.assertIn('lit 0.6 >', r['msg'])

    def test_special_keys(self):
        r = chk('file=c.json key="sup/*/%2Dm (min over regions of -value)" raw=0.25 lit=0.25 dir=down kind=c', 'F : (0.25:ℝ) ≤ m')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])
        r = chk('file=c.json key=sup/*/e raw=2.5 lit=2.5 dir=up kind=c', 'F : e ≤ 2.5')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])
        r = chk('file=c.json key=env/S raw=0.0153 lit=0.0153 dir=exact kind=input', 'F : S = 0.0153')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])
        r = chk('file=c.json key=env/S raw=0.0153 lit=0.0154 dir=exact kind=input', 'F : S = 0.0154')[0]
        self.assertEqual(r['status'], 'FAIL')


class RealCerts(unittest.TestCase):
    """A few tags against the real certificate files (skipped if the tree is absent)."""
    def setUp(self):
        if not os.path.isfile(os.path.join(n.ROOT, 's1spec', 'step4', 'p2', 'out', 'h1slab', 'summary.json')):
            self.skipTest('proof tree absent')

    def test_t1clock_exp_lnlam(self):
        b = 'file=s1spec/step4/p2/out/t1clock.json key=exp(lnlam.1) raw=6.740098339934878e-05 lit=6.75e-5 dir=up kind=d'
        self.assertEqual(chk(b, 'NLambdaOneUpper : lam1 ≤ 6.75e-5')[0]['status'], 'OK')
        b_bad = b.replace('lit=6.75e-5', 'lit=6.74e-5')
        self.assertEqual(chk(b_bad, 'NLambdaOneUpper : lam1 ≤ 6.74e-5')[0]['status'], 'FAIL')

    def test_h1_alpha_up_ok_and_too_small_fails(self):
        b = 'file=s1spec/step4/p2/out/h1slab/summary.json key=alpha_abs_max raw=0.00011738738414036986 lit=%s dir=up kind=d'
        self.assertEqual(chk(b % '1.1739e-4', 'N : |alpha| ≤ 1.1739e-4')[0]['status'], 'OK')
        self.assertEqual(chk(b % '1.1738e-4', 'N : |alpha| ≤ 1.1738e-4')[0]['status'], 'FAIL')

    def test_interval_object_real(self):
        b = ('file=s1spec/writeup/lemmaU/bulk/fix13_v37chain/t2_A/out/A_interface.json key=res.tight.gp[0] '
             'raw=0.242926424882122 lit=0.242926424882122 dir=down kind=c')
        r = chk(b, 'gp_ge : (0.242926424882122 : ℝ) ≤ gp')[0]
        self.assertEqual(r['status'], 'FAIL')  # lower endpoint is 0.242926424882122 - 2.13e-16: lit is above it
        b = b.replace('lit=0.242926424882122', 'lit=0.2429264248821')
        self.assertEqual(chk(b, 'gp_ge : (0.2429264248821 : ℝ) ≤ gp')[0]['status'], 'OK')

    def test_prof_tight_last_box_turning(self):
        b = ('file=s1_tight/prof/prof_tight.txt key="-re:^(?:\\S+ ){22}(\\S+)\\s*\\nEND\\s*\\Z" '
             'raw=3.4321117641018279 lit=3.4321 dir=down kind=c')
        self.assertEqual(chk(b, 'turning_ge : (3.4321 : ℝ) ≤ |S.turning S.X0|')[0]['status'], 'OK')


class ExactRows(unittest.TestCase):
    """WP20P (R_WP20S2 F-3): dir=exact rows compare as exact rationals with the certificate's double."""
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.old = n.ROOT
        n.ROOT = self.tmp
        open(os.path.join(self.tmp, 'e.json'), 'w').write(
            '{"lamt_residual_repr": "-0.2561532224577463", "x": 0.2561532224577463, "env": {"S0V": "0.0153"}}')
        open(os.path.join(self.tmp, 'r.sh'), 'w').write('MODA=25\nT=0.1\n')

    def tearDown(self):
        n.ROOT = self.old

    def test_regex_in_json_is_a_double(self):
        b = 'file=e.json key=re:lamt_residual_repr\\W+-(0\\.\\d+) raw=0.2561532224577463 lit=%s dir=exact kind=c'
        r = chk(b % '0.2561532224577463', 'L := 0.2561532224577463')[0]
        self.assertEqual(r['status'], 'FAIL', r['msg'])
        L = '0.256153222457746299056680072681047022342681884765625'
        r = chk(b % L, 'L := ' + L)[0]
        self.assertEqual(r['status'], 'OK', r['msg'])

    def test_json_number_exact(self):
        L = '0.256153222457746299056680072681047022342681884765625'
        self.assertEqual(chk('file=e.json key=x raw=0.2561532224577463 lit=%s dir=exact kind=c' % L, 'L := ' + L)[0]['status'], 'OK')
        self.assertEqual(chk('file=e.json key=x raw=0.2561532224577463 lit=0.2561532224577463 dir=exact kind=c',
                             'L := 0.2561532224577463')[0]['status'], 'FAIL')

    def test_string_input_is_decimal(self):
        self.assertEqual(chk('file=e.json key=env/S0V raw=0.0153 lit=0.0153 dir=exact kind=input', 'S := 0.0153')[0]['status'], 'OK')

    def test_text_file_is_decimal(self):
        self.assertEqual(chk('file=r.sh key=re:T=(\\S+) raw=0.1 lit=0.1 dir=exact kind=a', 'T := 0.1')[0]['status'], 'OK')


class SignedDefLiterals(unittest.TestCase):
    """UNITM_S1b (review R_UNITM_S1 R-2, F-T): negative literals in a `def ... where` block are read."""
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.old = n.ROOT
        n.ROOT = self.tmp
        json.dump({'neg': -0.5}, open(os.path.join(self.tmp, 'c.json'), 'w'))
        d = os.path.join(self.tmp, 'lean'); os.makedirs(d)
        self.lf = os.path.join(d, 'N.lean')
        open(self.lf, 'w').write('def modC : ModC where\n  lo := -0.50000001  -- lo down\n  hi := -0.49999999\n')
        n._defcache.clear()

    def tearDown(self):
        n.ROOT = self.old
        n._defcache.clear()

    def test_negative_def_literals(self):
        lits = n.def_literals(self.lf, 'lo')
        self.assertEqual([t[0] for t in lits], [n.Fr('-0.50000001')])
        t = 'file=c.json key=neg raw=-0.5 lit=%s dir=%s kind=c'
        # dir=down (lower end of a box): lit <= raw
        r = chk(t % ('-0.50000001', 'down'), 'lo : (C.lo : ℝ) ≤ x', self.lf, 'lo')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])
        # dir=up (upper end): lit >= raw
        r = chk(t % ('-0.49999999', 'up'), 'hi : x ≤ C.hi', self.lf, 'hi')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])
        # wrong side: an upper-end literal used as a lower bound fails
        r = chk(t % ('-0.49999999', 'down'), 'lo : (C.hi : ℝ) ≤ x', self.lf, 'hi')[0]
        self.assertEqual(r['status'], 'FAIL', r['msg'])
        r = chk(t % ('-0.50000001', 'up'), 'hi : x ≤ C.lo', self.lf, 'lo')[0]
        self.assertEqual(r['status'], 'FAIL', r['msg'])


class V40Reader(unittest.TestCase):
    """v40 pin stage: reader fixes for the UNREADABLE rows of Dec 9 (ChartNum range keys + literal-table dicts, quoted `@cert`
    in prose, two @cert tags in one docstring) and the --manifest option."""
    def setUp(self):
        self.tmp = tempfile.mkdtemp()
        self.old = n.ROOT
        n.ROOT = self.tmp
        L = {'A%d' % i: {'certified_upper': 1.5 + i, 'literal': str(1.6 + i)} for i in range(3)}
        L['lo'] = {'certified_lower': 0.25}
        L['both'] = {'certified_upper': 1.0, 'certified_lower': 0.5}
        json.dump({'b': {'literals': L}, 'r': {'x': 0.75}}, open(os.path.join(self.tmp, 'c.json'), 'w'))

    def tearDown(self):
        n.ROOT = self.old
        n._manifest_txt = None

    def test_range_key_and_certified_upper(self):
        r = chk('file=c.json key=b.literals.A0..A2 lit=1.6,2.6,3.6 dir=up kind=c', 'def F : Fin 3 → ℝ := ![1.6, 2.6, 3.6]')
        self.assertEqual([x['status'] for x in r], ['OK'], r[0]['msg'])
        r = chk('file=c.json key=b.literals.A0..A2 lit=1.6,2.4,3.6 dir=up kind=c', 'def F : Fin 3 → ℝ := ![1.6, 2.4, 3.6]')
        self.assertEqual(r[0]['status'], 'FAIL')           # 2.4 < certified upper 2.5

    def test_certified_bound_direction_must_agree(self):
        r = chk('file=c.json key=b.literals.A1 lit=2.6 dir=down kind=c', 'def F : ℝ := 2.6')[0]
        self.assertEqual(r['status'], 'FAIL', r['msg'])     # certified_upper used as a lower bound
        r = chk('file=c.json key=b.literals.lo lit=0.2 dir=down kind=c', 'def F : ℝ := 0.2')[0]
        self.assertEqual(r['status'], 'OK', r['msg'])
        r = chk('file=c.json key=b.literals.both lit=2 dir=up kind=c', 'def F : ℝ := 2')[0]
        self.assertEqual(r['status'], 'UNREADABLE', r['msg'])  # ambiguous: both ends given

    def test_quoted_cert_in_prose_is_not_a_tag(self):
        f = os.path.join(self.tmp, 'Q.lean')
        open(f, 'w', encoding='utf-8').write('/-- a chosen definition; not an enclosure, so no `@cert` tag). -/\ndef B : ℝ := 1\n')
        self.assertEqual(list(n.scan_lean(f)), [])

    def test_two_tags_in_one_docstring(self):
        f = os.path.join(self.tmp, 'T.lean')
        open(f, 'w', encoding='utf-8').write('/-- @cert file=c.json key=r.x raw=0.75 lit=0.8 dir=up kind=c\n'
                                             '@cert file=c.json key=b.literals.A0 lit=1.6 dir=up kind=c (feed, room 0.1) -/\ndef W : ℝ := 0.8\n')
        tags = list(n.scan_lean(f))
        self.assertEqual(len(tags), 2)
        self.assertNotIn('@cert', tags[0][1])
        r0 = n.check_tag_text(tags[0][1], tags[0][2])[0]
        self.assertEqual((r0['status'], r0['key']), ('OK', 'r.x'), r0['msg'])

    def test_extra_manifest_option(self):
        import hashlib
        h = hashlib.sha256(open(os.path.join(self.tmp, 'c.json'), 'rb').read()).hexdigest()
        self.assertFalse(n.pinned(os.path.join(self.tmp, 'c.json'))[0])
        mf = os.path.join(self.tmp, 'M.json'); json.dump({'stages': [{'outputs': [{'path': 'c.json', 'sha256': h}]}]}, open(mf, 'w'))
        n.MANIFESTS.append(mf); n._manifest_txt = None
        try:
            self.assertTrue(n.pinned(os.path.join(self.tmp, 'c.json'))[0])
        finally:
            n.MANIFESTS.remove(mf)


if __name__ == '__main__':
    unittest.main()
