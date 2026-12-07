module DGamma.CP5O19ExpandedCartesianSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19PairObservationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 O19LocalLabels :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (label : Action name key value world error -> RuleTag -> Type) -> Transitions first last -> Type
O19LocalLabels label trace = {action : _} -> (occurrence : LocatedActionOccurrence action trace) ->
  label action (transitionTag (locatedTransition occurrence))

export
0 o19LocatedNativeTag :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, before, afterState : SystemState name key value world error} ->
  (trace : Transitions first last) -> (step : Transition before afterState) -> OccursIn step trace ->
  (location : LocatedActionOccurrence (transitionAction step) trace **
    transitionTag (locatedTransition location) = transitionTag step)
o19LocatedNativeTag (MoreTransitions _ tail) step OccursHere =
  (MkLocatedActionOccurrence _ _ NoTransitions step tail Refl Refl ** Refl)
o19LocatedNativeTag (MoreTransitions head tail) step (OccursLater there) =
  case o19LocatedNativeTag tail step there of
    (MkLocatedActionOccurrence foundBefore foundAfter earlier found later exact split ** same) =>
      (MkLocatedActionOccurrence foundBefore foundAfter (MoreTransitions head earlier)
        found later exact (cong (MoreTransitions head) split) ** same)

public export
data O19OwnedPaperLabel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> Action name key value world error -> RuleTag -> Type where
  OwnedBeginLabel : {name, key, world, error : Type} -> {value : key -> Type} -> {owner : name} ->
    O19OwnedPaperLabel {name} {key} {world} {error} {value} owner (LBegin owner) LBeginTag
  OwnedIterLabel : {name, key, world, error : Type} -> {value : key -> Type} -> {owner : name} ->
    O19OwnedPaperLabel {name} {key} {world} {error} {value} owner (LAdvance owner) LIterTag
  OwnedFinishLabel : {name, key, world, error : Type} -> {value : key -> Type} -> {owner : name} ->
    O19OwnedPaperLabel {name} {key} {world} {error} {value} owner (LAdvance owner) LFinishTag
