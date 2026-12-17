To: shigma@cordis.io
Subject: Theorem 73 of "A Programming Paradigm for Spatiotemporal Composability": two checked counterexamples and a repaired, mechanized statement

Dear Yifan (and co-authors),

Thank you for the reply on cordiverse/cordis#91 in December. As you know, I have been mechanizing the calculus of Section 4 in Idris 2. The mechanization has now reached Theorem 73, and I would like to report what it found, because I believe both parts of the theorem are false as printed, for reasons that are easy to state and, I think, easy to fix.

Everything below is machine-checked (Idris 2 v0.8.0, `%default total`, no postulates, no `believe_me`). Repository: https://github.com/Termina1/dgamma, branch `cp5-thm73-scoping`, commit ec1b1bd15a1f27ba822da46ceee5661b69f190f4. The summary with paper line references is `PAPER-FINDINGS.md` at the repository root; line numbers below refer to the arXiv v2 text.

## 1. Part (1), canonical form (lines 2301–2305): the root-first order need not exist

Scenario. The orchestrator inserts a registrar R. R's activation registers a child C providing key k (Definition 47). The orchestrator then retires and removes C, and afterwards inserts a root P that also provides k, and retires P (but does not remove it). The trace is well formed, failure-free, quiet at the end, and uses fresh names throughout.

Part (1) requires the canonical sequence to place the orchestration steps at inserted fibers (O-Insert P, O-Retire P) before every lifecycle step. But P, retired yet still resident, still provides k: the last premise of O-Insert quantifies over all of dom(F_γ) (line 1281), and Lemma 57(2) explicitly excepts "an O-Insert … claiming a key of p_n" for a vestigial n. So the registration of C, which happens inside R's lifecycle step, is never admissible after P is resident. Every candidate canonical word therefore has to satisfy Register(C) < Remove(C) < Insert(P) < Register(C), a cycle.

Checked statement: `DGamma.CP5L3R69PaperEndpointRefuted.paperThm73Part1Refuted : Paper73CanonicalResult -> Void`, where `Paper73CanonicalResult` is the typed conclusion of Part (1) on that trace (same orchestration steps in order, roots before lifecycle steps, the rest after their registering step, one episode per fiber, "up to the names the reduction withdraws", with any Lemma-56 renaming fixing the external names).

Where the proof breaks, in two distinct places. (i) The hoist of P's insert is not even an adjacent Lemma 71(2) pair: the only activation neighbour acts on the child just registered, so the late insert would first have to cross C's O-Remove, a second orchestration step; that both reverses the input order and fails the key guard while C is still resident (`openNotAdjacent71`, `lateRootCrossingRemovalBlocked`, `paperRootFrontRegistrationBlocked`). (ii) Lemma 71(2) as printed is also false on its own, for a different reason: if L-Finish at m registers n and the next step is an O-Insert naming n as its parent, the actors differ and the activation does not register the inserted fiber, yet the insert is not applicable at the earlier cut because the parent is absent. The proof treats every premise of the insert as either local to the inserted fiber or relaxed by a smaller registry; parent presence is neither (line 1281). `literalLemma71Part2Refuted` checks this.

Runtime note. This is exactly the behaviour reported as cordiverse/cordis#358 (re-plugging a provider while the previous instance is still unloading leaves the new one FAILED); PR #359 proposes a fix. I reproduced #358 on main at 1a5b965 today.

## 2. Part (2), confluence (lines 2306–2307): independence modulo ≃ cannot give ≈

Scenario. Two roots whose effects touch no key at all and act on the ambient state as the involutions A = (0 1) and B = (1 2) on {0, 1, 2}. By Definition 33 "the part of a state that no key binds is thereby forgotten" by ≃, and (53) adds only dom(F) and the control fields, so the two roots are independent in the sense of Definition 60 (commutation and yield stability modulo ≃ hold trivially). Yet Part (2) concludes ≈ as well, and ≈ "compares the tables and the ambient state exactly" (lines 1664–1667). From 0, the order AB ends at 2 and BA at 1; no Lemma-56 renaming changes the ambient.

Checked statement: `DGamma.CP5ConfluencePaperCounterexampleRefutation.refutePrintedTheorem73Part2 : PrintedTheorem73Part2 -> Void`, with all printed hypotheses as types on the two native runs (same orchestration steps, Definition 60, Definition 69 quiescence, well-formedness, raw-name uniqueness, failure-freedom, effect functions in 𝔈* with exact inverses). The ≃ half of the conclusion holds at the identity renaming; the ≈ half fails for every renaming.

Where the proof breaks. Lemma 71(1) concludes that "the two orders reach the same γ_{t+2}", but its proof only has that the two state maps "commute by the first condition of Definition 60", i.e. modulo ≃. `refuteLemma71SameState` checks that two adjacent finishes with these effects do not reach the same state.

## 3. The gap is not only the ambient state: Definition 51's recovery is too weak

I first assumed the problem was confined to unbound ambient state. It is not. `DGamma.CP5Def60UnitTheoremCounterexample.refutePrintedUnitPart2` has a Unit ambient, three possible roots (Old and New providing the same service, never resident together, and a consumer depending on it), with all inverses the identity and the maps of distinct owners commuting exactly, so Definition 19 holds, not only Definition 60. Two executions with the same five orchestration commands end with the consumer's row holding True in one and False in the other. The two bits are ≃-equivalent at that key, the controls agree, and no renaming makes the exact rows equal. On the 12- and 4-step prefixes obtained by stopping after Old is removed, even the table domains differ.

The reason is in the definition of recovery. Definition 51, equation (47), requires g(δ) ≃ γ with the ≃ of Definition 33, to which only Active tables contribute (lines 1384–1392). Theorem 61, equation (56), and Theorem 73 need ≈, which compares all tables exactly. An inverse can satisfy (47) and still leave a binding in the table of a fiber that has finished unloading, because L-Unload applies the accumulator and changes the lifecycle but does not clear the table (lines 1420–1434). So strengthening the commutation hypothesis alone cannot repair Part (2); recovery has to constrain the tables of inactive owners too.

## 4. What does hold, and is proved

With the hypotheses of the theorem otherwise unchanged (same orchestration steps including the Definition-47 registrations up to the fresh-name correspondence, Definition 69, well-formed empty origin, raw-name uniqueness, failure-freedom), the following are proved and instantiated on non-trivial pairs of 16- and 18-step traces that genuinely differ in order:

- Part (2) under Definition 60 as printed plus "no effect writes the ambient state", with exact local undo (the inverse of each closed effect restores the owner's row exactly): one Lemma-56 renaming gives exact agreement of the ambient and of the owned tables up to the key equivalences of Definition 33, and ≃ on the original registries after Lemma-57 pruning of the names the reduction withdraws. `DGamma.CP5Theorem73Reached.theorem73ConfluenceOrderFreePrinted`.
- Part (2) under Definition 19 (exact commutation on all of Γ), with no ambient assumption, exact ≈ on the originals. `DGamma.CP5Theorem73Exact.theorem73ConfluenceOrderFreeExact` (under representation conditions that read the calculus's operations as total maps on Γ; these concern individual operations, not endpoints).
- Part (1), repaired: a deterministic canonical word that keeps the order of the external commands and the order of the generated controls separately, places a key-claiming root after the removal of an earlier provider of that key, and is otherwise ordered by support rank; it depends on the shared inputs only, whichever trace is used to build it. `DGamma.CP5Theorem73ReachedPart1.theorem73CanonicalOrderFreePrinted`, `DGamma.CP5Theorem73ExactCanonical.theorem73CanonicalOrderFreeExact`, `DGamma.CP5Theorem73.theorem73CanonicalFormOrderFreeDeterministic`.

The repairs the proofs suggest for the text: (a) in Lemma 71(2), require the parent of the inserted fiber to be present at the earlier cut (or restrict the lemma to root inserts), and in Part (1) replace unconditional root priority by guard-preserving placement: a root input that claims a key follows the removal of the earlier provider of that key, while input order and registration scope are kept; (b) in Definition 60, where effects can meet in the ambient state (which the paper itself mentions at line 1450), use the exact equality of Definition 19 rather than ≃, or drop ≈ from the conclusion of Part (2); (c) in Definition 51, require recovery to restore the owner's table exactly, not only up to ≃ on the active projection, which is also what the Cordis implementation actually does (`ctx.provide` deletes the row on dispose).

Earlier in the mechanization I also found four smaller mismatches between the definitions of Section 4 and what the proofs need (labelled A8, A10, A11 and A12 in `PAPER-FINDINGS.md`); they are listed there with the same kind of checked evidence.

I would be glad to walk through any of the modules, and happy to be told where I have misread the paper. If it is useful, I can prepare a short erratum note in the paper's notation.

Best regards,
[Name]
