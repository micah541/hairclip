# UNITM_CLEAN: cleanup of the uncommitted E02S/ and ModM/ Lean work so it can be aggregated

29 Nov 2026. Repo `agents/lean/CWFlow`, HEAD 6f28928. No statement changed, no lake build, no commit.
Records are in this directory: `LOG.md`, `pre/` (pre-copies + SHA256SUMS), `diffs/`, `logs/`, `checks/`, `out/`, `snap/`, `tools/`.

## Changes
| item | file | change |
|---|---|---|
| F-1 | `ModM/E2Mod.lean` | local `cont_u0'` deleted; its 2 uses now call `FFDerive.cont_du0 (D := D) α` (same fact) |
| F-1 | `ModM/M3Lemmas.lean` | `+ import ModM.FFDerive`; duplicate `ga_abs` deleted (FFDerive's is the same statement) |
| F-1 | `ModM/E0LeadFF.lean` | `+ import ModM.FFDerive`; the `ModM.FFc` copy block deleted (173 lines incl. `open FFc`) |
| F-4 | `UNITM_M3b/tools/gate2b.py` (new; gate2.py unchanged) | adds nodes `E0:g_c0` (25 ≤ 36.5329) and `E0:g_c1` (0 ≤ 8995.30) |
| docstrings | `NlPairFinal2:10,73`, `NlPairNum0:76`, `E02S/Statement:87`, `NlPairFinal:25` | `NlIntGam` proved; `NlIntPsi` derived; `[0, x_χ₁]`; `nlPair_of_modC` marked **conditional** |
| RM3 F-4 | `ModM/NlPairRed2.lean` (new) | `nlPair_reduction2 : nlPair_reduction_statement` via `lam_gram2` (NlPairRed unchanged, so consumers still use `nlPair_reduction`) |
| aggregators | `ModM/All2.lean`, `All6.lean` (new) | All2 imports all 63 other ModM modules, lists the superseded files, and has 5 guards. All6 = All5 + E02S.All + ModM.All2 + Cells.E02SLink |

- `E02S/All` already imports all 44 other E02S modules, so no `E02S/All2` was needed.
- `Cells/E02SLink` was recompiled without edits: rc=0 against the current E02S. Its sha is 9b0c2152, the WP20Q snapshot.

## Checks
- **Statement identity** (`checks/stmt_cmp.json`). Statements were dumped with `#check @`/`#print`, in both default pp and pp.all, before and after the edits. 242 of 244 entries are identical:
  - the 79 kept declarations of the 10 files;
  - the 17 `FFc` copies against their FFDerive originals;
  - all 25 FFDerive declarations.

  The only difference is the deleted E2Mod helper `ModM.cont_u0'`, whose name now resolves to FFDerive's `cont_u0'`.
- **Compiles** (lq.sh 4000, per file, `autoImplicit=false`). All rc=0 with 0 errors:
  - M3Lemmas, E2Mod and the 8 M3b files, in dependency order. Nothing else imports them.
  - E02S/Statement, NlPairNum0, NlPairFinal, NlPairFinal2, NlPairRed2, Cells/E02SLink, ModM/All2, All6.

  The post-dump file imports FFDerive together with M3/M3b, which shows that F-1 is resolved.
- **gate2b**: run twice, and the output is byte-identical (`out/gate2b_run{1,2}.json`, sha 2afc2460). all_ok, 18 nodes.
- **Lints**:
  - int_lint and int_plus_lint: 0 hits in 111 files;
  - forbidden-token scan: 0 hits;
  - numerics_table --strict: ModM 148 OK, E02S 227 OK, Cells 101 OK, 0 FAIL.
- **Axiom guards**: 251 guards, all `[propext, Classical.choice, Quot.sound]` (`axiom_guards.txt`).

## For Micah
- `commit_filelist.txt` has **111 files**: E02S/ 45, ModM/ 64, Cells/E02SLink.lean and All6.lean. It equals the set of untracked Hairclip files.
  - Before committing, run a lake build of `CWFlow.Hairclip.All6`.
- Dependents of the docstring-edited files were not recompiled, and the per-file oleans predate them. Cells/Table.olean was rebuilt by the All5 build; its source is unchanged. Lake will rebuild all of these.
- Still open:
  - the unproved superseded statements in `E02Block` (`E02_hair_block_statement`, `E02_hair_block_of_mod`), which have no guard;
  - the pins for gate2b, the certificates and the 159 unpinned E02S rows;
  - the RM6 F-2 restatement onto `NumModFF`;
  - the ModHyp2 wiring (RM4 F-2).
