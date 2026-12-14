module DGamma.L2R60LocatedResetMap

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R60OwnerEffectShape

%default total
%unbound_implicits off

||| One selected native insert/remove generator. Its reached check and
||| physical occurrence are retained; neither whole-route classification
||| nor an ordering/availability assertion follows from this form.
export
0 locatedResetMap : {first, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {trace : Transitions first last} -> {actor : Nat} ->
  (before, after : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (action : Action Nat Bool (\_ => Unit) Unit String) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} action before = Just (tag, after)) ->
  (0 occurs : OccursIn (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) action tag checked) trace) ->
  (0 owns : actionOwner action = actor) ->
  (0 reset : Either (action = ORemove actor)
    (parent : Parent Nat ** comp : Component Bool (\_ => Unit) Unit String ** action = OInsert actor parent comp)) ->
  OwnerEffectShape actor (traceGeneratorMap (ActualForwardGenerator before after
    (fst fixtureDictionaries) (snd fixtureDictionaries) action tag checked occurs owns))
locatedResetMap {actor} before after action tag checked occurs owns reset = OverwritesEffect emptyContext write
  where
    0 write : (state : EffectState Nat Bool (\_ => Unit) Unit) ->
      partialEffectMapFor (fst fixtureDictionaries) (snd fixtureDictionaries) action tag before state =
        Just (setEffectTable @{fst fixtureDictionaries} actor emptyContext state)
    write state = case reset of
      Left removed => replace {p = \a => partialEffectMapFor (fst fixtureDictionaries) (snd fixtureDictionaries) a tag before state =
        Just (setEffectTable @{fst fixtureDictionaries} actor emptyContext state)} (sym removed) Refl
      Right (_ ** _ ** inserted) => replace {p = \a => partialEffectMapFor (fst fixtureDictionaries) (snd fixtureDictionaries) a tag before state =
        Just (setEffectTable @{fst fixtureDictionaries} actor emptyContext state)} (sym inserted) Refl
