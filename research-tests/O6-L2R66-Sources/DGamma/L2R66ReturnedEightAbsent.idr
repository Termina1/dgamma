module DGamma.L2R66ReturnedEightAbsent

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
import DGamma.L2R66ReturnedNameAbsent
import Data.Nat
import Decidable.Decidable
import Decidable.Equality.Core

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

||| Name 8 is missing at the actual returned base, before the publisher life.
export
0 returnedEightAbsent : (returned : CanonicalReleaseReturn publishingReadySource) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 8 (registry (canonicalDestination publishingReadySource returned)) = Nothing
returnedEightAbsent returned = returnedNameAbsent returned 8 Refl
