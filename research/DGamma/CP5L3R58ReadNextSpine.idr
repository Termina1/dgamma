module DGamma.CP5L3R58ReadNextSpine

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48NativeYield
import DGamma.CP5L3R48UndoSpine
import DGamma.CP5L3R56ComposePath
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R56FramePath
import DGamma.CP5L3R58AdvanceSplit
import DGamma.CP5L3R58SpineReady
import DGamma.CP5L3R58SplitHeadOccurs
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| On one original nonempty program cursor, traverse actual Frames only
||| until the next Yield. The isolated source does not advance through a
||| Frame, and the same actor is carried through an own retirement.
public export
0 l3r58ReadNextSpine :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, cursor, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {step : StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)} ->
  {rest : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {startUndo, endUndo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {isolated : EffectState name key value world} -> {remaining : Transitions cursor last} ->
  (prior : Transitions first cursor) -> (0 split : appendTransitions prior remaining = whole) ->
  L3R48UndoSpine nameEq keyEq actor component view remaining (step :: rest) startUndo endUndo ->
  L3R56ForeignPath keyEq actor whole isolated (projectEffectState @{nameEq} cursor) ->
  L3R58SpineReady nameEq keyEq actor whole component view step rest startUndo endUndo isolated
l3r58ReadNextSpine {nameEq} {keyEq} {actor} prior split
    (L3R48SpineFrame _ _ _ _ _ {edge} {tail} role remaining) path =
  l3r58ReadNextSpine (appendTransitions prior (MoreTransitions edge NoTransitions))
    (l3r58AdvanceSplit prior edge tail split) remaining
    (l3r56ComposePath path (l3r56FramePath nameEq keyEq actor edge (l3r58SplitHeadOccurs prior edge tail split) role))
l3r58ReadNextSpine prior split (L3R48SpineYield _ _ _ _ _ {first} {middle} {edge} {tail} native remaining) path =
  MkL3R58SpineReady first middle prior edge tail split native remaining path
