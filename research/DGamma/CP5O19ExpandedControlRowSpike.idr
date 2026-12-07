module DGamma.CP5O19ExpandedControlRowSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Input describes actual occurrences in the left spine, with their exact
||| actor. This restriction does not include insertions, controls or Unload.
public export
0 O19OwnedPaperActivations :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  name -> Transitions before afterState -> Type
O19OwnedPaperActivations owner spine =
  {first, last : SystemState name key value world error} ->
  (step : Transition first last) -> OccursIn step spine ->
  (PaperActivationStep step, transitionActor step = owner)

||| The row carries the original control's exact entire fiber back to its
||| reached pre-cut, and an equation for the very same chain's crossed sites.
public export
record O19ControlWordRow
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error}
  (source : Transitions initial sourceFinal) (earlier : Transitions initial before)
  (spine : Transitions before rightBefore) (right : Transition rightBefore rightAfter)
  (later : Transitions rightAfter sourceFinal)
  (controlled : name) (fiber : Fiber name key value world error) where
  constructor MkO19ControlWordRow
  controlWord : O19WordRow name key world error value protocol nameEq keyEq source earlier spine right later
  0 controlAtCut : lookupFiber @{nameEq} controlled (registry before) = Just fiber
  0 controlRowSites : o19CrossingSites (cursorDerivation (mixedRowCursor (wordRow controlWord))) =
    o19RowSites (transitionCount earlier) (transitionCount spine)
