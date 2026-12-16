module DGamma.L2R66ReturnedDecision

import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66OriginalDeclarations
import DGamma.L2R66SnapshotDecision

%default total
%unbound_implicits off

||| Use the indexed observation of the very R54-base result passed in.
||| A Boolean query sees only names and declarations and has no access to
||| cells or proof-bearing registries.
export
0 returnedDecision : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (query : List (Nat, List Bool) -> Bool) ->
  query (declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (bindings (registry (canonicalDestination publishingReadySource returned)))) =
  query [(5, [False]), (4, [True]), (3, []), (0, [])]
returnedDecision (actor ** actual) query =
  snapshotDecision {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    query [(5, [False]), (4, [True]), (3, []), (0, [])]
    (runtimeSnapshot (publishingRootCut 2))
    (runtimeSnapshot (canonicalDestination publishingReadySource (actor ** actual)))
    (snd (normalizedObservations actual)) originalDeclarations
