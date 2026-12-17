module DGamma.CP5L3R64SnocMatched

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64ProgramWord
import DGamma.Metatheory
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Read one more checked matched head of the actual residual. Previous
||| letters and their evidence are retained unchanged, in order.
public export
0 l3r64SnocMatched :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} ->
  {view : View name (dependencies (componentDependencies component))} ->
  {start : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {letters : List (L3R61Forward whole)} ->
  (located : LocatedActionOccurrence (LAdvance actor) whole) ->
  (native : L3R48NativeYield nameEq keyEq actor (locatedTransition located) component view step rest undo) ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole (beforeActionOccurrence located)) ->
  L3R64ProgramWord nameEq keyEq actor component start (step :: rest) letters ->
  L3R64ProgramWord nameEq keyEq actor component start rest
    (letters ++ [MkL3R61Forward nameEq keyEq actor component view step rest located undo
      (L3R61Matched nameEq keyEq actor located component view step rest undo native) stamp])
l3r64SnocMatched {nameEq} {keyEq} {actor} {component} located native stamp (L3R64WordEnd _ _ _ _) =
  L3R64WordHead nameEq keyEq actor component located native stamp Refl (L3R64WordEnd nameEq keyEq actor component)
l3r64SnocMatched {nameEq} {keyEq} {actor} {component} located native stamp
    (L3R64WordHead _ _ _ _ old previous origin exact tail) =
  L3R64WordHead nameEq keyEq actor component old previous origin exact (l3r64SnocMatched located native stamp tail)
