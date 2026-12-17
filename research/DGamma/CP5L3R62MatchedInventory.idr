module DGamma.CP5L3R62MatchedInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Lands
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62AdvanceInventory
import DGamma.CP5L3R62AllSnoc
import DGamma.CP5L3R62AppendCaptureAt
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62LengthSnoc
import DGamma.CP5L3R62ProgramAt
import DGamma.CP5L3R62ReadRunningBlock
import DGamma.Metatheory
import Data.List
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Integrate a native matched success (Iter or nonempty Finish), read on
||| the exact edge. The current program suffix and the fixed undo advance
||| together; the prior captures and their original stamps are reused.
public export
0 l3r62MatchedInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {letters : List (L3R61Forward whole)} -> {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (located : LocatedActionOccurrence (LAdvance actor) whole) ->
  (native : L3R48NativeYield nameEq keyEq actor (locatedTransition located) component view step rest undo) ->
  L3R62Inventory nameEq keyEq whole (beforeActionOccurrence located) letters ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) **
    L3R62Inventory nameEq keyEq whole
      (appendTransitions (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) NoTransitions))
      (letters ++ [MkL3R61Forward nameEq keyEq actor component view step rest located undo
        (L3R61Matched nameEq keyEq actor located component view step rest undo native) stamp]))
l3r62MatchedInventory nameEq keyEq actor {first} {whole} {component} {view} {step} {rest} {undo} located native previous =
  l3r62AdvanceInventory nameEq keyEq actor located captured (nativeTag native) (nativeChecked native) (nativeEdgeExact native) advance previous
  where
    0 captured : L3R61Capture nameEq keyEq actor located component view step rest undo
    captured = L3R61Matched nameEq keyEq actor located component view step rest undo native

    0 label : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) -> L3R61Forward whole
    label stamp = MkL3R61Forward nameEq keyEq actor component view step rest located undo captured stamp

    0 advance : {selected : List (L3R61Forward whole)} -> L3R62ActorAt nameEq keyEq actor whole (beforeActionOccurrence located) selected ->
      (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) **
        L3R62ActorAt nameEq keyEq actor whole
          (appendTransitions (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) NoTransitions)) (selected ++ [label stamp]))
    advance {selected} observed = case l3r62ReadRunningBlock (nativeSource native) observed of
      (stamp ** consumed ** (program, count, running, block)) => case nativeDestination native of
        Left (empty, _, found) => (stamp ** l3r62AppendCaptureAt located captured stamp Refl
          (nativeTag native) (nativeChecked native) (nativeEdgeExact native) found
          (L3R62Active component (selected ++ [label stamp]) (trans (l3r62LengthSnoc selected (label stamp))
            (trans (cong S count) (sym (trans (cong length (trans program (cong (\tail => consumed ++ (step :: tail)) empty)))
              (l3r62LengthSnoc consumed step)))))) running block)
        Right (_ ** _ ** (_, _, found)) => (stamp ** l3r62AppendCaptureAt located captured stamp Refl
          (nativeTag native) (nativeChecked native) (nativeEdgeExact native) found
          (L3R62Reloading component (selected ++ [label stamp]) (consumed ++ [step]) (trans program (appendAssociative consumed [step] rest))
            (trans (l3r62LengthSnoc selected (label stamp)) (trans (cong S count) (sym (l3r62LengthSnoc consumed step))))
            (l3r62AllSnoc {last = label stamp} running Refl)) running block)
