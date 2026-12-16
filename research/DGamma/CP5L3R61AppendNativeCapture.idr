module DGamma.CP5L3R61AppendNativeCapture

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61CaptureInstalled
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R61ReadStamp
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce this physical prefix extension from the located native capture.
||| Derive its current Begin from the original; no caller-selected stamp,
||| projected forward application, or resulting plan is assumed.
public export
0 l3r61AppendNativeCapture :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {letters : List (L3R61Forward whole)} -> {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  (located : LocatedActionOccurrence (LAdvance actor) whole) ->
  (native : L3R61Capture nameEq keyEq actor located component view step rest undo) ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (0 empty : bindings (registry first) = []) ->
  L3R61PrefixPlan nameEq keyEq whole (beforeActionOccurrence located) letters ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) **
    L3R61PrefixPlan nameEq keyEq whole (appendTransitions (beforeActionOccurrence located)
      (MoreTransitions (locatedTransition located) NoTransitions))
      (letters ++ [MkL3R61Forward nameEq keyEq actor component view step rest located undo native stamp]))
l3r61AppendNativeCapture {nameEq} {keyEq} {actor} {whole} {component} {view} {step} {rest} {undo}
    located native aligned empty previous = add (l3r61ReadStamp nameEq keyEq actor located aligned empty (l3r61CaptureInstalled native))
  where
    0 add : (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located)) ->
      (stamped : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located) **
        L3R61PrefixPlan nameEq keyEq whole (appendTransitions (beforeActionOccurrence located)
          (MoreTransitions (locatedTransition located) NoTransitions))
          (letters ++ [MkL3R61Forward nameEq keyEq actor component view step rest located undo native stamped]))
    add stamp = (stamp ** L3R61PrefixAdvance nameEq keyEq whole
      (MkL3R61Forward nameEq keyEq actor component view step rest located undo native stamp) Refl previous)
