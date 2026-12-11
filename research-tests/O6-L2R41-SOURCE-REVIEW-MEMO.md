# L2R41 regular independent source review — immutable

Range `5077cf171f4828893181b933cc6319202a198037..46348e018c72fa24b921afcbbd2314073c22433b`; tree `17523fef16a781bfb3d3ecf54b22c658bdbbf4a4`. Standstill `2eed3d4314b65d78cc133d3d30f378f15ad2b8cb0f61d2d1834d63eb4a665e14`; incremental D plan `dff3e8253c430cf49bd5069e20e511411a9c2ded9d241b959a1e18062c38d983`. Review is read-only and source-only; do not treat it as native or artifact validation. R39 source is frozen and unchanged, still checked-partial after `224a0c71`.

## Claims to test adversarially

* E: `actualRoot45Endpoint` inhabits production `CanonicalEndpointRelation` plus both literal empty withdrawal observations and actual generation correspondence indexed by the **same produced endpoint's** generations. Source is the exact R38 integration, not a second run. No list-order or whole-state equality from extensionality.
* H: `classifyRoot45Lookup` exhausts all actually found cells, incl 1/2/all above 5 excluded by the checked sibling state; 3 is ChildOf 0. `closeRegistryHealth` inverts actual binding membership with the existing public production lemma, checks target resolution at the entire actual registry and folds all entries separately for quiet and noFailed. `actualRoot45Healthy` checks both ends of that same integrated package from their own cells. No orphan Q3 or substituted R33 result.
* N: `ReleaseOrder` carries lists/instructions only. `interpretReleaseOrder` consumes checked `ReleaseRoute` plus ready same-owner roster/source validity, returning the actual new route. Review exact intermediate retention in `OrderThen`, Preservation at the actual shared edge in `OrderBelow`, freshness/roster rebuilding and root list indices, real nonzero R30 braids from `deferRelease`. `actualTripleReversed` uses authentic old [1,2,3], then [2,3,1], [3,1,2], [3,2,1], with both root declarations (4/True,5/False). Task is not to sort/normalize arbitrary traces. Third raw retired child is not R38 surviving Child3.
* `actualTripleReleaseObservations` composes literal external orchestration and ordered terminal snapshot over the real chain. `actualReversedTriplePhases` applies the R32 phase/distance proof to the actual return at cut 13 and the last True release, not to an independently stipulated destination and not a claim that the original total distance was already 0.
* `reorderedRootPhase` extracts the physically stored root spines and proves ordered snapshot agreement through the cut and every real checked root transition. The right edge is compared to the output of the checked replay at its actual snapshot. `actualReversedRootPhaseAgrees` applies on the real original/returned runs. Do not equate this with unchanged individual internal witness ordinals or ordered registry records with their erased proofs.
* `releaseOrderLength` provides the fixed cut offset after the same common prefix. It does not assert release labels occur at the same internal positions.

## Boundaries for disposition

No full `CanonicalSchedule` for R38/R39, no normalization, no independent canonical capital, no Thm 73, no gate to change any frozen premise/field/hole. Check all new declarations are total and meet proof erasure, no disguised `reachedBlocksFollowOrder`/B25, no assumption smuggling or changes to protected bytes/census. Check the actual release and surviving-child proofs do not conflate distinct fixtures. Native D/job receipts and exact archive byte grant are for house verification, not reviewer re-elaboration.

## Scope

- `research-tests/O6-L2R41-Sources/DGamma/L2R41EndpointBridge.idr`
- `research-tests/O6-L2R41-Sources/DGamma/L2R41RegistryHealth.idr`
- `research-tests/O6-L2R41-Sources/DGamma/L2R41ReleaseInterpreter.idr`
- `research-tests/O6-L2R41-Sources/DGamma/L2R41ReleasePhase.idr`
- `research-tests/O6-L2R41-Sources/DGamma/L2R41ReleaseRoster.idr`
- `research-tests/O6-L2R41-Sources/DGamma/L2R41ReleaseScript.idr`
- `research-tests/O6-L2R41-Sources/DGamma/L2R41ReleaseTriple.idr`
- `research-tests/O6-L2R41-Sources/DGamma/L2R41Root45Endpoint.idr`
- `research-tests/O6-L2R41-Sources/DGamma/L2R41Root45Health.idr`
- `research-tests/O6-L2R41-Sources/DGamma/L2R41Root45HealthPair.idr`
