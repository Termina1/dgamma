module DGamma.R271JoinGrammar

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268AppendReadWord
import DGamma.R268ImageRibbon
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R270OwnerImageRead

%default total
%unbound_implicits off

||| Only a separately certified owner core may be paired with the
||| ordered image grammar. The result is on the literal joined segment,
||| not on the crossed prefix or on an independently chosen replay.
public export
0 r271JoinGrammar : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {initial, final : SystemState name key value world error} -> {target : Transitions initial final} ->
  {at : Nat} -> (outer : R268NativeCut target at) -> {ownerWord : List (Action name key value world error, RuleTag)} ->
  (ownerRead : R268ReadWord (cutBack outer) ownerWord) -> {points : List Nat} ->
  (ribbon : R268ImageRibbon target points) -> (window : R270OwnerImageRead outer ownerRead ribbon) ->
  ActorLifecycleCore nameEq owner (cutFront (readSplit ownerRead)) ->
  OrderedForcedRootBundle nameEq owner (cutFront (readSplit ownerRead)) [] (cutFront (readSplit (imageRead window))) ->
  ActorLifecycleOnly nameEq owner (cutFront (readSplit (joinedRead window)))
r271JoinGrammar {nameEq} {owner} outer ownerRead ribbon window coreGrammar bundleGrammar =
  replace {p = \joined => ActorLifecycleOnly nameEq owner (cutFront (readSplit joined))} (sym (joinedExact window))
    (glue ownerRead (imageRead window) coreGrammar bundleGrammar)
  where
    0 glue : {xs, ys : List (Action name key value world error, RuleTag)} ->
      (left : R268ReadWord (cutBack outer) xs) -> (right : R268ReadWord (cutBack (readSplit left)) ys) ->
      ActorLifecycleCore nameEq owner (cutFront (readSplit left)) ->
      OrderedForcedRootBundle nameEq owner (cutFront (readSplit left)) [] (cutFront (readSplit right)) ->
      ActorLifecycleOnly nameEq owner (cutFront (readSplit (r268AppendReadWord left right)))
    glue (MkR268ReadWord (MkR268NativeCut _ core _ _ _) _) (MkR268ReadWord (MkR268NativeCut _ bundle _ _ _) _) grammar ordered =
      ActorWithForcedRoots core grammar bundle ordered
