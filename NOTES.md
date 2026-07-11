# 48-cdc-verify — coordinator verification of the OpenAI CDC proof (2026-07-11)

Source: cdn.openai.com cdc_proof.pdf / cdc_prompt.pdf (announced 2026-07-10; GPT-5.6 Sol
Ultra, 64 subagents, <1h; commentary from Alon/Wood/Bloom; community scrutiny ongoing).
Extracted texts: cdc_proof.txt, cdc_prompt.txt.

## Coordinator line-by-line verification (same day): NO FLAW FOUND
The proof: reduce to loopless cubic (Jaeger, classical); nowhere-zero F2^3-flow
(Kilpatrick/Jaeger 8-flow, classical); at each vertex edges a,b,c with labels x,y,z=x+y
distinct nonzero; local sets {t,t+x},{t+x,t+z},{t,t+z} satisfy the 0-or-2 condition for any
t; endpoint consistency reduces to the F2-linear system t_u+t_v+eps_e f(e)=d_e; solvability
(Lemma 2.2) via duality: any dual family (eta_e) vanishing on im L satisfies per-vertex
constraints forcing sum_e eta_e(g_v,e) = parity of nonzero eta's at v (two cases: lambda=0
=> all in {0, eta*_W}, even count; lambda=1 => all three nonzero); summing double-counts
each nonzero-eta edge => 0 in F2 => d in im L. Every step checked, incl. the 2-dim W
(x != y since z != 0), the multigraph/parallel-edge cases, and Lemma 2.1's cycle
decomposition (degree 0/2). The two classical inputs (cubic reduction; 8-flow theorem) are
genuinely classical and correctly cited.

## Adversarial computational verification: cdc_stress.py — 270/270
Implemented the FULL construction (exact F2 arithmetic): random NZ F2^3-flows -> g/d ->
solve (4) by Gaussian elimination -> P_e -> M_s -> verify exact-double-cover. 40 independent
flows on each of: theta (3 parallel edges), K4, PETERSEN, flower snarks J5+J7, Blanusa-1;
plus 30 random cubic bridgeless graphs. 0 failures; Lemma 2.2's system was solvable for
EVERY flow; every emitted cover verified as a genuine CDC (M_s degrees 0/2, each edge in
exactly two M_s). The mechanism closes precisely where the field was stuck (halving the
8-flow quadruple cover), incl. on the Petersen graph.

## Banked candidate: LC-CDC-LEAN
Formalize the proof in Lean/Mathlib. Honest scoping: the NEW content (Lemmas 2.1 + 2.2 +
the construction) is small — F2-linear algebra + parity + cycle decomposition — and very
formalizable with the two classical inputs (cubic reduction, 8-flow theorem) as NAMED
HYPOTHESES; discharging those two classically is a much larger lift (Mathlib flow theory is
thin). A conditional machine-checked verification would be a genuine community service
while scrutiny is ongoing, and it is exactly our lane (trust layer). NOT launched — user
decides.


## LC-CDC-LEAN: DONE (2026-07-11, same session)
CDCCore.lean in the spine (C:/Conjectures/.../LeanMathlibTrial/CDCCore.lean); axiom gate
PASS 528 (7 new theorems, axiom-clean). The proof's new content fully machine-checked
(vertex parity by kernel decide; Lemma 2.2 by the duality argument; the packaged
construction with sigma-invariance, cardinality 2, and the 0-or-2 count). Classical inputs
named. Dart encoding (V x Fin 3 + loopless involution) — multigraph-native.
