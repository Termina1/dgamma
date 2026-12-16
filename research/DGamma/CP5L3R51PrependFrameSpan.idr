module DGamma.CP5L3R51PrependFrameSpan

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R51MeasuredPrefix
import DGamma.CP5L3R51OffsetBoundary
import DGamma.CP5L3R51RetainedSpan
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| A Frame at offset zero joins the interval since the opening. At positive
||| offset it precedes the retained prior yield, so the interval is unchanged.
public export
0 l3r51PrependFrameSpan :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {component : Component key value world error} -> {view : View name (dependencies (componentDependencies component))} ->
  {start, middle, origin : SystemState name key value world error} ->
  {actualPrefix : Transitions middle origin} -> {offset : Nat} ->
  (edge : Transition start middle) ->
  (0 role : Either (Not (actor = actionOwner (transitionAction edge))) (transitionAction edge = ORetire actor)) ->
  L3R51RetainedSpan nameEq keyEq actor component view actualPrefix offset ->
  L3R51RetainedSpan nameEq keyEq actor component view (MoreTransitions edge actualPrefix) offset
l3r51PrependFrameSpan {start} edge role
    (MkL3R51RetainedSpan _ _ span split (L3R51AtOpening _ _ _ _ _) width frames) =
  MkL3R51RetainedSpan start NoTransitions (MoreTransitions edge span)
    (cong (MoreTransitions edge) split) (L3R51AtOpening _ _ _ _ _) (S width) (L3R51PrefixStep role frames)
l3r51PrependFrameSpan edge _
    (MkL3R51RetainedSpan anchor _ span split
      (L3R51AfterYield _ _ _ _ _ {edge = priorYield} beforeYield native) width frames) =
  MkL3R51RetainedSpan anchor (appendTransitions (MoreTransitions edge beforeYield) (MoreTransitions priorYield NoTransitions)) span
    (cong (MoreTransitions edge) split) (L3R51AfterYield _ _ _ _ _ (MoreTransitions edge beforeYield) native) width frames
