module DGamma.L2R22SelectedObservations

import Builtin
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5L2R1ChildRelocation
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18NativePassage
import DGamma.L2R19Root5Passage
import DGamma.L2R20Frontier
import DGamma.L2R21AlignedBarrier
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Observe an unrelated installed fiber across an arbitrary actual native
||| edge using a DIFFERENT lawful lookup dictionary. Exchange the observed
||| lookup results, not the dictionary or the transition proof.
export
0 foreignLookupSeenAcrossNative : {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (observer : DecEq name) -> (wanted : name) -> (step : Transition before afterState) ->
  (0 foreign : Not (wanted = actionOwner (transitionAction step))) ->
  lookupFiber {name} {key} {value} {world} {error} @{observer} wanted (registry afterState) =
  lookupFiber {name} {key} {value} {world} {error} @{observer} wanted (registry before)
foreignLookupSeenAcrossNative {name} {key} {world} {error} {value} {before} {afterState}
  observer wanted (Fired ne ke action tag checked) foreign =
  trans (lookupFiberDecEqCoherent observer ne wanted (registry afterState))
    (trans (childForeignLookupFrame ne ke wanted {before} {afterState} action tag checked foreign)
      (lookupFiberDecEqCoherent ne observer wanted (registry before)))
