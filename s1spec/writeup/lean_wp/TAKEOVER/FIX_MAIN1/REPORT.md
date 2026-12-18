# FIX_MAIN1: text fix round 1 for R_MAIN (2026-12-17)

Scope:
- Files edited: `paper/hairclip.tex`, `STATUS_TAKEOVER.md`, `s1spec/writeup/lean_wp/TAKEOVER/PUNCHLIST_CLOSEOUT.md`.
- Repo HEAD: `1089a00`, uncommitted.
- Pre-edit copies and their sha256: `pre/` (`pre/SHA256SUMS.txt`).
- Post-edit sha256: `POST_SHA256.txt`.
- Every edit, with the verbatim old and new text: `EDITS.md`.
- Edit index and number sources: `LOG.md`.

## Findings addressed

| finding | what changed | edits |
|---|---|---|
| F-1 | Theorem 1.1 restated as exactly the conclusion of `hairclip_blowup` (see the list below). | P1-*, P2-main-theorem, P3-G0-*, P5-p1p2, P5-endgame-* |
| F-2 | STATUS header refreshed (current status, dated R_MAIN note, §1–7 marked as Dec 8–9 snapshot). "1-to-1" corrected in STATUS and punchlist P1.2. `maxRecDepth` options added to the "0 overrides" claims (paper §6.1, STATUS, punchlist §0). Punchlist P3.5 ClosureSigns wording corrected to Lean's non-strict disjunction. P4.1 marked done. F-1 added to P5.1. | S1–S5, L1–L7 |
| F-3 | C-1 is described as a hand proof carried inside `Cert4.handoff`: abstract, §5.2 intro and (c), §6.1 trust list, audit-table rows, Prop. "outside" (ii) and (vi). §5.2 also says `hairclip_blowup` takes `0 < t1 < T*` from Cert4. | P1-abstract-2, P5-c1-*, P6-trust, P6-tab-s4/C1 |
| F-4 | Trust list rewritten field by field from `Main/Statement.lean`, labelling [N] fixed-number fields and [A] analysis fields. The [A] fields are `F3Reg`, `HJWCert` (N+A), `FluxShellNumW.W57` (N+A) and the 24 [L] fields of `NumUCanonOC` (N+A). They are stated as hypotheses not yet proved in Lean. The "reduces exclusively to kernel + arb + CAPD" claim is replaced by the actual trust list. | P6-trust, P6-intro |
| §0.4 | The 7 stale citations are replaced by the modules actually in the chain (see the list below). | P4-*, P6-tab-*, P8-* |

What the restated Theorem 1.1 (F-1) now says:
- the flow is the `IsMaximalCDF` flow from `Γ0`, and it is reflection symmetric;
- there are `t1 > 0` and `0 < λ1 ≤ 6.75e-5` with `T − t1 ≤ 2.1e-17`;
- all `EndgameConclusion` clauses hold, with rate, tip energy and single point on `[t1, T)` only;
- the constants are `hairclipConsts` with abar = 1e-6;
- a remark lists what Lean does not say: no `t1` value, no `λ1` lower bound, `λ1` not equated with `λ(t1)`, S1
  existence is a hypothesis, uniqueness of `b2` is not proved.

The new proposition "Established outside the Lean theorem" moves out of the theorem, each item labelled [C] or [H] with
its source:
- embeddedness of `Γ0` and Krawczyk uniqueness of `b2`;
- the `t1` interval and `λ1 ∈ [6.49e-5, 6.75e-5]`;
- abar ≤ 2.14039e-7;
- the trapping numbers;
- smooth far convergence ((P3′), hand proof; the Lean `P3/*` is not connected);
- the self-intersection at `t1` (via C-1).

How the 7 stale citations (§0.4) were replaced:

| stale citation | replacement |
|---|---|
| `Flux2.NumFlux2` / `Flux2/Flux2.lean` | `Flux3`/`FluxM`, constants `Flux2/ConstsR`; NumFlux2 is mentioned only as false and unreachable |
| `LemmaU/Closure.lean` | `LemmaU/PropU`, `Glue/PropUCanon` |
| `Zone3/Assemble.lean` | `Z3D`, `Zone3V2`, `Glue/LemmaNCanon` |
| `SA_level_statement`, `SA_leaf_statement`, `ModM.NumNl` | removed from the trust list |
| `out_v38`/`v39` | v40 manifest, plus the closed step-4 manifest for t1clock and the axis crossing |

## Numbers touched

All numbers touched match Lean. Sources are in `LOG.md` §5.
- B^fine is now Lean's `BhFine`.
- The zone-III `(b1, bz)` are now Lean's padded `(0.42016, 0.014306)`. The paper's old values were an overclaim.
- The new Zone3V2 margin is x1.53.
- No other values changed. Numbers moved to the "outside" proposition keep their values and now carry sources.

## Not done / open

- **LaTeX compile pending.** There is no LaTeX in WSL. Only a brace/environment/ref/cite balance check was run, and it
  is clean (`balance_post.txt`). `check_paper_refs.py` was not run.
- **The Lean docstring of `HairclipMain.lean` still says "1-to-1" with the paper.** Lean edits were out of scope.
  It should be fixed in a Lean round, together with the Cert4 docstring mention of C-1 (F-3).
- **Not rewritten:** the v44-route numbers of the old `H6/EndFace` paragraph (x1.85 etc.) and the v37 flux numbers are
  kept, but labelled as not the Lean route.
- **Not verified:** whether `H6/EndFace` theorems are reachable from `hairclip_blowup`. They are imported, but I did no
  constant-reachability run.
- **Not checked:** the step-4 time origin (Γ0 at t = 0.001 in step 4 versus t = 0 in Lean) is still unchecked, as in
  R_MAIN N-3. The paper now says "time since Γ0" per `STEP4_RESULT.md`:138 and attributes the link to C-1.
- **Not touched:** the author line still lists the co-author. That was not part of this round.
