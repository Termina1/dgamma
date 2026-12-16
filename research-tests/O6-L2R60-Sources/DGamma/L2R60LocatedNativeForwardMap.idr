module DGamma.L2R60LocatedNativeForwardMap

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R60OwnerEffectShape
import DGamma.L2R60NativeMapSpine
import DGamma.L2R60NativeMapAtOccurrence

%default total
%unbound_implicits off

||| Apply an indexed native census to the actual-forward generator, reusing
||| the exact checked occurrence, rather than asking for its effect map.
export
0 locatedNativeForwardMap : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> {actor : Nat} -> NativeMapSpine trace ->
  (before, after : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (ne : DecEq Nat) -> (ke : DecEq Bool) -> (action : Action Nat Bool (\_ => Unit) Unit String) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, after)) ->
  (0 occurs : OccursIn (Fired ne ke action tag checked) trace) -> (0 owns : actionOwner action = actor) ->
  OwnerEffectShape actor (traceGeneratorMap (ActualForwardGenerator before after ne ke action tag checked occurs owns))
locatedNativeForwardMap spine before after ne ke action tag checked occurs owns =
  case replace {p = \actor => OwnerEffectShape actor (partialEffectMap edge)}
    (trans (sync action checked) owns) (nativeMapAtOccurrence spine occurs) of
    KeepsEffect keep => KeepsEffect (\origin => trans (nativeRead origin) (keep origin))
    OverwritesEffect table writes => OverwritesEffect table (\origin => trans (nativeRead origin) (writes origin))
  where
    0 edge : Transition before after
    edge = Fired ne ke action tag checked

    0 nativeRead : (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
      traceGeneratorMap (ActualForwardGenerator before after ne ke action tag checked occurs owns) origin = partialEffectMap edge origin
    nativeRead origin = Refl

    0 sync : (act : Action Nat Bool (\_ => Unit) Unit String) ->
      (0 check : checkedApplyAction @{ne} @{ke} act before = Just (tag, after)) ->
      transitionActor (Fired {before} {afterState = after} ne ke act tag check) = actionOwner act
    sync (OInsert _ _ _) _ = Refl
    sync (ORetire _) _ = Refl
    sync (ORemove _) _ = Refl
    sync (LBegin _) _ = Refl
    sync (LAdvance _) _ = Refl
    sync (LDivert _) _ = Refl
    sync (LLeave _) _ = Refl
    sync (LUnload _) _ = Refl
