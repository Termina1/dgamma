# L3R27 — receipt index

Raw root `/Users/vyacheslavshebanov/Work/dgamma-raw/l3r27/`. Times are UTC, 2026-12-15. Source `89633cc786278451ff16724aa872c2724659ed97` → `2b9ee9466222b8ff1911f19ded7a27c9892bc797`.

Proof interval `14:34:13.224612`–`14:54:28.031496`. 33 light starts, 26 guarded bindings (A 8, B 7, C 11), seven uncredited elaboration failures (A 1, C 6). Largest passing proof peak 420,724,736 B; largest rejected peak 281,640,960 B.

| Raw artifact | SHA-256 | Scope |
|---|---|---|
| `start.md` | `71b4833c9600a8d0e4d60ea837fc5da7582dc2572b2175ecad4ca967c26a8907` | Prior accepted verdict and seal; entry clock and checkpoint |
| `R26-REVIEW-READBACK.md` | `75b2ddbbb015453cd6641cdf842b93147a6c157abcdba00af71a3f97899241f8` | Prior independent ACCEPT, no pending P2 |
| `C04-PRIME-RULING.md` | `673058d54532e8e14e161f623c48239a6e72b5809b252ceb76524f736589d3bb` | Exact one-shot lexical companion authorization |
| `SOURCE-GATE.log` | `42b2d38f51976eccb1b5ab69130a1927751a2432f61268c80bc71925d86ac733` | Clean lane source, production, R205 and census |
| `SOURCE-CLOSURE.json` | `e038dea65944d982b216b33aaf800b80b1154bd30b012d02b6837299f3816524` | Tracked textual dependency closure, Git blob and source pins |
| `PROTECTED-ALIAS-REFERENCES.txt` | `e0908b16fa2e42ff9270bffcb06c2a5c9e43669949bb9f5ffe926a0d4ed7d7ce` | No unresolved protected or deletion proof references in that closure |
| `PROOF-GIT.log` | `2b3504aa1d22fffcc4642da1f6388a74f89a247e233ef4fee206eccbc942e992` | Exact guarded binding ancestry and receipt footers |
| `PROOF-INDEX.json` | `e5298d408146b652e96e188410a0301d1ed02a19ae00a2e71811043938bffb3b` | All 33 proof natives, statuses, source/receipt pins and serial interval |
| `PROOF-PINS-VERIFIED.log` | `3413380e495d2c1ce9bd1e0d3a5c70385a125deb37881b06b64a7e698c0f5bc9` | All 26 proof receipts reverified after validation |
| `VALIDATION-PLAN.txt` | `de0ca13745a6f151ae0ae5f142738a9998783cdcda6f74ea03af66e4e9fab012` | Exact changed plus transitive dependents plan |
| `VALIDATION-STAGES.json` | `cb7d1b46abc9f25d945842ecce2b7fd91543af6a94733e3da98f03935b03b5ab` | Native intervals, receipt pins, independence and RSS |
| `INCREMENTAL-VERIFIED.log` | `83078e9363c775ef0f6f0ab251b70ce2491b8dd043d0b65cd36c6be3fbe8db00` | D26/26 and separate quiet seeded package/207 |

| Validation artifact | SHA-256 | Native interval (UTC) | Count / guard (GiB) / peak RSS / monitor peak sum / conservative peak sum (B) |
|---|---|---|---|
| `package/dgamma/receipt.json` | `dddea64a6fa1b26ca10242c9ad4924abfe222316cd1dde919e1abdde542a1772` | 14:54:47.117637–14:55:04.152157 | 207 seeds, zero Building / 18 / 1,029,292,032 / 1,029,292,032 / 1,029,292,032 |
| `d01-light/result.json` | `a7de28c05594a243484b0604793412ff5e3103129dab7f8d742ebc1733b25b8a` | 14:55:12.903569–14:55:20.699779 | 26/26 / 18 / 420,724,736 / 1,060,831,232 / 1,303,642,112 |

Maximum lane-validation overlap: four pairwise transitively import-independent light natives. The conservative bound sums terminal peaks of natives with overlapping individual intervals. No validation failure or cache refresh.

| Selected result | Guarded proof receipt | SHA-256 |
|---|---|---|
| Actual child excludes vestigial control | `a01-1/CP5L3R27RejectChildfulVestigial/receipt.json` | `c017cb382bdd5f51d5619562afbe250260681c01646d281d0462acd7768cc3ce` |
| Read actual ordinary forward control | `a02-1/CP5L3R27ReadForwardOrdinary/receipt.json` | `bed50714f21bf11d41b54c01f86c8b7628bbee12eb13678215c33246d23a2ecb` |
| Read actual ordinary control at backward preimage | `a03-1/CP5L3R27ReadBackwardOrdinary/receipt.json` | `d0b783e2678d0a2df2191350f102a225aa5818ff0640fcd7e2d184f42552eb0f` |
| Classify the mapped current stamp in the actual native scan | `a08-1/CP5L3R27ClassifyPeerStamp/receipt.json` | `ecdecbb424b9206fdf938422d222cdaafbd974876e3253a1c3e0db1429488aa4` |
| Frame a checked located birth through its own stamped suffix | `b02-1/CP5L3R27FinalCellFromLocatedBirth/receipt.json` | `0243b3e09627facc9701c7cf9102fa23566634d27b226060efd324846d962090` |
| Read Root at the real final cell | `b03-1/CP5L3R27ReadFinalRoot/receipt.json` | `4f083363d2eada30f092e4dc4cf37282b3fa05dd05f51a34628f0f8c11024bd8` |
| Exclude retained right peer using the chosen inverse | `b06-1/CP5L3R27RejectForwardRetainedPeer/receipt.json` | `e81b2df33bed2c53c03d2bf5cfd404a67aa510360062cb4a0cc7fad8a7da0056` |
| Exclude retained left peer using the chosen inverse | `b07-1/CP5L3R27RejectBackwardRetainedPeer/receipt.json` | `10e934f65bd0196275f2bfea48a18ccad986771f96fb50c8b60e437f428c8652` |
| Actual ordinary right closing peer under A9 | `c01-1/CP5L3R27ForwardClosingPeer/receipt.json` | `82d5eaa6f94b2228b85f6a7b177485e8d1ea7196116ddd31f573304c51c5edcc` |
| Actual ordinary left closing peer under A9 | `c02-1/CP5L3R27BackwardClosingPeer/receipt.json` | `ffde1436b2b68dafcf79b4318968b48860e27952d2969c1bc07e333a55447f5c` |
| Finite coverage from the opposite current-generation lookup | `c07-2/CP5L3R27NoFinitePeer/receipt.json` | `0a7f810de064ecd59ceaddb110be5f459b7f8504a27d945b69208860a0e2c0b2` |
| Finite right-row obstruction to any supplied chosen endpoint | `c08-2/CP5L3R27ForwardFiniteObstruction/receipt.json` | `32ea39eaa0ed4b2302809b79b8659bef8c1b5d421e1a0362b3ef74480f1e6d06` |
| Finite left-row obstruction to any supplied chosen endpoint | `c09-1/CP5L3R27BackwardFiniteObstruction/receipt.json` | `0ec55a8d15e17222eabc42b9f33d056d10a54093cb147d081f5427a58c2dabb7` |
| Actual R26 left cut plus final child gives an exact same-component closing peer | `c10-1/CP5L3R27ForwardChildfulCutPeer/receipt.json` | `b44c305c8d6c5b5c18c0bc360147812484c9cb34e487f6031057184da0bc03c5` |
| Actual R26 right cut plus final child gives an exact same-component closing peer | `c11-1/CP5L3R27BackwardChildfulCutPeer/receipt.json` | `166e25f9516ece8b846ef3b94fc68798724132c59334ff6640fbc5ccb56827c4` |
| Either finite obstruction lifts to research CP3 chosen result under A9 | `c12-1/CP5L3R27ObstructChosenConfluenceResult/receipt.json` | `69f8c43817c276803af9c423c25511e6d8ae9a9b13f65ba91b49de36adf49bf5` |

Uncredited nonpasses (all had one correctly attributed `Building`):
- `a05-1`: missing explicit constructor indices with `%unbound_implicits off`. Receipt `a05-1/CP5L3R27PeerStamp/receipt.json` SHA-256 `8ebc683ada90ead14a83c08dfc6a81b360056a18300eb5030810a9a9294c9a59`.
- `c04-1`: runtime `Dec` rejected erased refutation. Receipt `c04-1/CP5L3R27CheckObservedClosingAt/receipt.json` SHA-256 `c693a65c868960e0029e63fc4c4c58accff37133c3e6b6035cb29d2cc07e10d0`.
- `c04-2`: pattern lambda did not elaborate in the erased dependent certificate. Receipt `c04-2/CP5L3R27CheckObservedClosingAt/receipt.json` SHA-256 `3cb94dbee00feef1c2b6aad620c3270bf93e5d77c864ca12893a58201cbab9da`.
- `c04-3`: missing explicit key in the local lookup-equals-`Nothing` type. Receipt `c04-3/CP5L3R27CheckObservedClosingAt/receipt.json` SHA-256 `32209c63fda9fe81c271c33692fe16c1cb32ef40bc584626ef8ff35abd594292`.
- `c04-prime-1`: one authorized lexical edit eliminated that diagnostic; local dependent `Subset` predicates still stuck (identical printed sides). Receipt `c04-prime-1/CP5L3R27CheckObservedClosingAt/receipt.json` SHA-256 `a04450a92a90e9e7e00460160011cc1f48ae3f2158ad289795896744b9cf8f9e`.
- `c07-1`: reducible consumer needed explicit `observe` and indices. Receipt `c07-1/CP5L3R27NoFinitePeer/receipt.json` SHA-256 `ed88ea25e409293b365378ae02b541b997755592f09029d4839853a8dcbdb3ad`.
- `c08-1`: missing direct import of `L3R27ObservedClosingAt`. Receipt `c08-1/CP5L3R27ForwardFiniteObstruction/receipt.json` SHA-256 `3703558fb36157f93afb25dbd88956f0f2fe31ce62e1c46a79523688da679643`.

C04 and the one authorized C04′ were fully reverted. No old exhausted or parked seam retried.
