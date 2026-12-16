module DGamma.CP5L3R62LandingInventory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48StageYield
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R60LandingCapture
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Evaluated
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62AdvanceInventory
import DGamma.CP5L3R62AppendCaptureAt
import DGamma.CP5L3R62Inventory
import DGamma.CP5L3R62LengthSnoc
import DGamma.CP5L3R62ProgramAt
import DGamma.CP5L3R62ReadRunningBlock
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Integrate the native nonempty successful landing. It appends exactly
||| one letter, then records the actual pushed Unloading row. Its suffix
||| thereafter can cross a foreign close without acquiring any letter.
public export
0 l3r62LandingInventory :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (actor : name) ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {letters : List (L3R61Forward whole)} -> {component : Component key value world error} ->
  {parent : Parent name} -> {bit : Bool} -> {table : OwnedTable key value (componentProvisions component)} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (located : LocatedActionOccurrence (LAdvance actor) whole) ->
  (native : L3R60LandingCapture nameEq keyEq actor (actionBeforeState located) (actionAfterState located) component parent bit table undo view step rest) ->
  (0 exact : locatedTransition located = Fired nameEq keyEq (LAdvance actor) LDivertTag (landingChecked native)) ->
  L3R62Inventory nameEq keyEq whole (beforeActionOccurrence located) letters ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) **
    L3R62Inventory nameEq keyEq whole
      (appendTransitions (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) NoTransitions))
      (letters ++ [MkL3R61Forward nameEq keyEq actor component view step rest located undo
        (L3R61Landing nameEq keyEq actor located component view step rest undo native exact) stamp]))
l3r62LandingInventory nameEq keyEq actor {whole} {component} {view} {step} {rest} {undo} located native exact previous =
  l3r62AdvanceInventory nameEq keyEq actor located captured LDivertTag (landingChecked native) exact advance previous
  where
    0 captured : L3R61Capture nameEq keyEq actor located component view step rest undo
    captured = L3R61Landing nameEq keyEq actor located component view step rest undo native exact

    0 label : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) -> L3R61Forward whole
    label stamp = MkL3R61Forward nameEq keyEq actor component view step rest located undo captured stamp

    0 advance : {selected : List (L3R61Forward whole)} -> L3R62ActorAt nameEq keyEq actor whole (beforeActionOccurrence located) selected ->
      (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) **
        L3R62ActorAt nameEq keyEq actor whole
          (appendTransitions (beforeActionOccurrence located) (MoreTransitions (locatedTransition located) NoTransitions)) (selected ++ [label stamp]))
    advance {selected} observed = case l3r62ReadRunningBlock (landingSource native) observed of
      (stamp ** consumed ** (program, count, running, block)) =>
        (stamp ** l3r62AppendCaptureAt located captured stamp Refl LDivertTag (landingChecked native) exact (landingDestination native)
          (L3R62Unloading component (selected ++ [label stamp]) (consumed ++ [step]) rest
            (trans program (appendAssociative consumed [step] rest))
            (trans (l3r62LengthSnoc selected (label stamp)) (trans (cong S count) (sym (l3r62LengthSnoc consumed step))))) running block)
