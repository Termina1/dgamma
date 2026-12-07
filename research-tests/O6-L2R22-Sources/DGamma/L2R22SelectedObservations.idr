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

||| Beyond the old PAIR-aligned class: for every selected native Root4
||| passage, the new first edge may use arbitrary checked dictionaries.
||| The shared old cut and the unrelated Child2 lookup still persist.
export
0 arbitrarySelectedChild2Lookup : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {new : Transitions (anchorState 0) last} ->
  (passage : NativeRootPassage Nat Bool Unit String (\key => Unit) (fst root5Advanced) new) ->
  (0 atSelectedBirth : S (transitionCount (passagePrefix passage)) = 6) ->
  (0 selected : transitionAction (passageNewRoot passage) = OInsert 4 Root (anchorComponent True)) ->
  lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 2 (registry (passageNewMiddle passage)) =
    Just (retireFiber (freshFiber (anchorComponent False) (ChildOf 0)))
arbitrarySelectedChild2Lookup passage atSelectedBirth selected =
  trans (foreignLookupSeenAcrossNative (fst fixtureDictionaries) 2 (passageNewRoot passage) distinct)
    (trans (cong (\source => lookupFiber {name = Nat} {key = Bool} {value = \key => Unit} {world = Unit} {error = String}
      @{fst fixtureDictionaries} 2 (registry source)) (advancedSelectedCutState passage atSelectedBirth)) Refl)
  where
    0 distinct : Not (the Nat 2 = actionOwner (transitionAction (passageNewRoot passage)))
    distinct eq = no (trans eq (cong actionOwner selected))
      where
        0 no : Not (the Nat 2 = 4)
        no Refl impossible
