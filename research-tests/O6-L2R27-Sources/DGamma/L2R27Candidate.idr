module DGamma.L2R27Candidate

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
import DGamma.L2R5RootCatalog
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R23CandidateWord
import DGamma.L2R23SelectedPhase
import DGamma.L2R26WordBirth
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R27Source
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Projection of the checked source's actual elementary input labels,
||| with selected Root4/Remove2 inverted at slots 9 and 10.
public export
registeredAlternative : List (Action Nat Bool (\key => Unit) Unit String)
registeredAlternative = [registeredAction 0, registeredAction 1, registeredAction 2,
  registeredAction 3, registeredAction 4, registeredAction 5, registeredAction 6,
  registeredAction 7, registeredAction 8, registeredAction 10, registeredAction 9, registeredAction 11]

||| The old selected-move record fixes the whole alternative word. No
||| premise identifies candidate and source states or dictionaries.
export
0 registeredMoveWord : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (registeredState 0) last} ->
  {trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run} ->
  (step : AdmittedDistanceMove Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail trail) ->
  (0 atSelected : S (length (prefixWord step)) = 10) ->
  nativeActionWord trail = registeredAlternative
registeredMoveWord step atSelected = oldMoveWordReframed step
  [registeredAction 0, registeredAction 1, registeredAction 2, registeredAction 3, registeredAction 4,
   registeredAction 5, registeredAction 6, registeredAction 7, registeredAction 8]
  [registeredAction 11] (ORemove 2) (OInsert 4 Root (anchorComponent True))
  (cong pred atSelected) Refl

||| Read the actual root catalog in every independent realization.
export
0 registeredAlternativeCatalog : {last : SystemState Nat Bool (\key => Unit) Unit String} ->
  {run : Transitions (registeredState 0) last} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) run) ->
  (0 labels : nativeActionWord trail = registeredAlternative) ->
  scanRootCatalog 0 trail = [MkRootCatalogEntry 0 0 registeredParent, MkRootCatalogEntry 9 4 (anchorComponent True),
    MkRootCatalogEntry 11 5 (anchorComponent False)]
registeredAlternativeCatalog trail labels = trans (catalogFromNativeLabels 0 trail) (trans (cong (labelCatalog 0) labels) Refl)
