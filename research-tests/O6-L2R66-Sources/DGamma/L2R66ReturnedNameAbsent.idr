module DGamma.L2R66ReturnedNameAbsent

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R44CanonicalRun
import DGamma.L2R53ReadySource
import DGamma.L2R66RosterHasName
import DGamma.L2R66ReturnedDecision
import DGamma.L2R66RosterMissing

import Data.DPair
import Data.Fin
import DGamma.CP4RuntimeBindings
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66OriginalDeclarations
import DGamma.L2R66SnapshotDecision

%default total
%unbound_implicits off

||| Read one return-side native lookup from the selected name query.
||| The only caller premise is evaluation on the certified literal list.
export
0 returnedNameAbsent : (returned : CanonicalReleaseReturn publishingReadySource) -> (wanted : Nat) ->
  (0 absent : rosterHasName (fst fixtureDictionaries) wanted [(5, [False]), (4, [True]), (3, []), (0, [])] = False) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} wanted (registry (canonicalDestination publishingReadySource returned)) = Nothing
returnedNameAbsent returned wanted absent = rosterMissing (fst fixtureDictionaries) wanted
  (registry (canonicalDestination publishingReadySource returned))
  (trans (returnedDecision returned (rosterHasName (fst fixtureDictionaries) wanted)) absent)
