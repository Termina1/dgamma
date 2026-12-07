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

||| Only local executable crossing classes. Production core parenting is
||| separate; Retire and Remove need no extra lookup premise here.
public export
data O19ExpandedRightLabel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> name -> Action name key value world error -> RuleTag -> Type where
  ExpandedPaperLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
    {left, right : name} -> {action : Action name key value world error} -> {tag : RuleTag} ->
    O19OwnedPaperLabel right action tag -> O19ExpandedRightLabel left right action tag
  ExpandedChildLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
    {left, right : name} -> (child : name) -> (component : Component key value world error) ->
    Not (child = left) -> O19ExpandedRightLabel left right (OInsert child (ChildOf right) component) OInsertTag
  ExpandedControlLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
    {left, right : name} -> (controlled : name) -> {action : Action name key value world error} -> {tag : RuleTag} ->
    O19LocalControl controlled action -> Not (controlled = left) -> O19ExpandedRightLabel left right action tag

export
0 o19PaperFromLabel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} -> {owner : name} ->
  (step : Transition before afterState) -> (action : Action name key value world error) -> (tag : RuleTag) ->
  transitionAction step = action -> transitionTag step = tag -> O19OwnedPaperLabel owner action tag ->
  (PaperActivationStep step, transitionActor step = owner)
o19PaperFromLabel step _ _ exact tagged OwnedBeginLabel =
  (PaperBeginStep exact tagged, trans (o19TransitionActorOwner step) (cong actionOwner exact))
o19PaperFromLabel step _ _ exact tagged OwnedIterLabel =
  (PaperIterStep exact tagged, trans (o19TransitionActorOwner step) (cong actionOwner exact))
o19PaperFromLabel step _ _ exact tagged OwnedFinishLabel =
  (PaperFinishStep exact tagged, trans (o19TransitionActorOwner step) (cong actionOwner exact))

export
0 o19OwnedActivationsFromLabels :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (owner : name) -> (spine : Transitions before afterState) ->
  O19LocalLabels (O19OwnedPaperLabel owner) spine -> O19OwnedPaperActivations owner spine
o19OwnedActivationsFromLabels owner spine classes step member =
  case o19LocatedNativeTag spine step member of
    (loc ** tag) => o19PaperFromLabel step (transitionAction step) (transitionTag (locatedTransition loc)) Refl (sym tag) (classes loc)

export
0 o19EmbedLocatedTagged :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, enter, exit, last : SystemState name key value world error} ->
  (global : Transitions first last) -> (earlier : Transitions first enter) ->
  (segment : Transitions enter exit) -> (later : Transitions exit last) ->
  (exact : appendTransitions earlier (appendTransitions segment later) = global) ->
  {action : Action name key value world error} -> (local : LocatedActionOccurrence action segment) ->
  (lifted : LocatedActionOccurrence action global **
    (locatedActionOrdinal lifted = transitionCount earlier + locatedActionOrdinal local,
     transitionTag (locatedTransition lifted) = transitionTag (locatedTransition local)))
o19EmbedLocatedTagged global earlier segment later exact
  (MkLocatedActionOccurrence before afterState inside step tail labelled bodyExact) =
  (MkLocatedActionOccurrence before afterState (appendTransitions earlier inside) step (appendTransitions tail later) labelled
    (trans (appendTransitionsAssociative earlier inside (MoreTransitions step (appendTransitions tail later)))
      (trans (cong (appendTransitions earlier)
        (trans (sym (appendTransitionsAssociative inside (MoreTransitions step tail) later))
          (cong (\serial => appendTransitions serial later) bodyExact))) exact)) **
    (o19TransitionCountAppend earlier inside, Refl))
