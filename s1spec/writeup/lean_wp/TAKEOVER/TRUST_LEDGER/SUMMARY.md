# What must still be taken on trust

**One sentence.** Lean proves "if these facts hold, the clip becomes singular"; most of the facts are finite computations, but some are still hand proofs, and the largest ones concern the run from the starting curve to the hand-off time.

## The count
The premises have 531 separate fields:
- 507 are numerical inequalities, checked by interval arithmetic. All but those of step 4 were confirmed by a second program.
- 20 need a hand proof.
- 3 only say that something is smooth or integrable.
- 1 is true by definition.

Two objects are also assumed to exist: the shrinker S1 and the function f3. If they did not exist, the theorem would be empty.

## The biggest items
1. **Theorem P2** (the flow stays near the computed curve in the late phase). A long hand proof. It had real errors, now repaired. Lean cost: 20,000-50,000 lines.
2. **The rest of the link from Gamma0 to the hand-off.** 7,000-14,000 lines. A first split is already in Lean.
3. **S1 exists.** Hand argument plus the CAPD program. Both can be replaced by a Lean proof: 2,300-4,900 lines.
4. **19 fields are about all functions v**, for example the coercivity of the linear operator. The paper calls them "fixed numbers". That is wrong.

## What the older lists missed
- Most of those 19 fields. For 9 of them the Lean proof already exists but is not used.
- Some step-4 bounds use ordinary floating point plus a safety factor, justified by hand.
- I found no replay of the proof by a second Lean kernel.

## Order I recommend
1. Use the Lean proofs that already exist, and remove the easy clauses (under 1,000 lines). This removes 14 of the 23 non-numerical fields.
2. At the same time: the coercivity lemma, the change of gauge, and the existence of S1.
3. Then the remaining small reductions. After about 8,000-17,000 lines, no hand proof is left in the first three groups of premises.
4. Then the first-exit argument for the early phase.
5. Theorem P2 last.

## What stays, even at the end
The Lean kernel, the definitions, and the large interval computations. The evolution data are too big for the kernel. Best honest claim: every mathematical step is in Lean; the finite computations are outside.

Line counts are estimates, good to a factor of two.
