module DGamma.CP5L3R62AppendCaptureAt

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Lands
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62AppendBlock
import DGamma.CP5L3R62ExtendStamp
import DGamma.CP5L3R62ProgramAt
import DGamma.CP5L3R62ProgramInstalled
import DGamma.Metatheory
import Data.List
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Extend an existing running episode with one already read native head.
||| The new letter uses precisely the inventory's stamp and prior undo.
public export
0 l3r62AppendCaptureAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {selected : List (L3R61Forward whole)} -> {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {undo, pushed : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {parent : Parent name} -> {bit : Bool} -> {table : OwnedTable key value (componentProvisions component)} ->
  {life : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)} ->
  (located : LocatedActionOccurrence (LAdvance actor) whole) ->
  (native : L3R61Capture nameEq keyEq actor located component view step rest undo) ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located)) ->
  (0 actualPush : pushLocalUndo @{keyEq} (componentProvisions component) undo
    (snd (l3r61Evaluated (MkL3R61Forward nameEq keyEq actor component view step rest located undo native stamp))) = pushed) ->
  (tag : RuleTag) -> (0 checked : checkedApplyAction @{nameEq} @{keyEq} (LAdvance actor) (actionBeforeState located) = Just (tag, actionAfterState located)) ->
  (0 exact : locatedTransition located = Fired nameEq keyEq (LAdvance actor) tag checked) ->
  (0 found : lookupFiber @{nameEq} actor (registry (actionAfterState located)) = Just (MkFiber component parent bit table life)) ->
  L3R62ProgramAt {name} {whole} component
    (selected ++ [MkL3R61Forward nameEq keyEq actor component view step rest located undo native stamp]) pushed life ->
  All (\letter => l3r61Lands letter = False) selected ->
  L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component
    (actionBeforeState located) (actionAfterState (episodeBegin stamp)) id undo selected ->
  L3R62ActorAt nameEq keyEq actor whole
    (appendTransitions (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) NoTransitions))
    (selected ++ [MkL3R61Forward nameEq keyEq actor component view step rest located undo native stamp])
l3r62AppendCaptureAt {nameEq} {keyEq} {actor} {whole} {selected} {component} {view} {step} {rest} {undo} {pushed}
    {parent} {bit} {table} {life} located native stamp actualPush tag checked exact found program running block =
  case l3r62ExtendStamp stamp (LAdvance actor) tag checked
      (trans (installedAtFound nameEq actor (actionAfterState located) (MkFiber component parent bit table life) found)
        (l3r62ProgramInstalled program)) of
    (nextStamp ** sameBegin) =>
      replace {p = \edge => L3R62ActorAt nameEq keyEq actor whole
        (appendTransitions (beforeActionOccurrence located) (MoreTransitions edge NoTransitions)) (selected ++ [label])}
        (sym exact) (L3R62On nameEq keyEq actor whole _ found program nextStamp
          (replace {p = \opening => L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal opening) component
            (actionAfterState located) (actionAfterState opening) id pushed (selected ++ [label])}
            (sym sameBegin) (l3r62AppendBlock running block singleton)))
  where
    0 label : L3R61Forward whole
    label = MkL3R61Forward nameEq keyEq actor component view step rest located undo native stamp

    0 singleton : L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component
      (actionAfterState located) (actionBeforeState located) undo pushed [label]
    singleton = L3R61CapturedStep nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component
      (actionAfterState located) located native stamp Refl (\_ => Refl) L3R56Stay
      (replace {p = \inverse => L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component
        (actionAfterState located) (actionAfterState located) inverse pushed []}
        (sym actualPush) (L3R61CapturedDone nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component (actionAfterState located) L3R56Stay))
