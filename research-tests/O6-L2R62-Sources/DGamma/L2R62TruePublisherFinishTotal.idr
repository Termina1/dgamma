module DGamma.L2R62TruePublisherFinishTotal

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R53Publisher
import DGamma.L2R61OwnedHostLife
import DGamma.L2R61TruePublisherHostLife
import DGamma.L2R62HostComponentAtFinish
import DGamma.L2R62SingletonOwnerProvides

%default total
%unbound_implicits off

||| The actual callback supplies the installed key, and the actual
||| checked pair identifies that payload and its singleton declaration.
||| No equality between independently captured undo closures is used.
export
0 truePublisherFinishTotal : (actor : Nat) ->
  (0 start, middle, after : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 initial : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} actor (registry start) = Just (freshFiber (publishingRoot True) Root)) ->
  (0 began : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin actor) start = Just (LBeginTag, middle)) ->
  (0 finished : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance actor) middle = Just (LFinishTag, after)) ->
  (row : Fiber Nat Bool (\_ => Unit) Unit String **
    (lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
       @{fst fixtureDictionaries} actor (registry after) = Just row,
     lookupBinding {key = Bool} {value = \_ => Unit} @{snd fixtureDictionaries} True (ownedValues (fiberTable row)) = Just (),
     TransitionComponentTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
       (Fired {before = middle} {afterState = after} (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance actor) LFinishTag finished)))
truePublisherFinishTotal actor (MkSystemState () cells) middle after initial began finished = case truePublisherHostLife actor of
  (host ** (fresh, installed)) => case hostComponentAtFinish host cells middle after
    (trans initial (cong Just (sym fresh))) began finished of
      (found, component) => (hostDone host ** (found, installed,
        atPayload (hostDone host) found (singletonOwnerProvides (snd fixtureDictionaries) True () (hostDone host)
          (cong (\c => dependencies (componentProvisions c)) (trans component (cong fiberComponent fresh))) installed)))
  where
    0 atPayload : (row : Fiber Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
        @{fst fixtureDictionaries} actor (registry after) = Just row) ->
      (0 provides : ActiveFiberProvidesAll (snd fixtureDictionaries) row) ->
      TransitionComponentTotal (fst fixtureDictionaries) (snd fixtureDictionaries)
        (Fired {before = middle} {afterState = after} (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance actor) LFinishTag finished)
    atPayload row found provides reached actual _ = case justInjective (trans (sym found) actual) of
      Refl => provides
