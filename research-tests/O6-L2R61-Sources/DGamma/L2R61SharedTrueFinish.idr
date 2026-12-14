module DGamma.L2R61SharedTrueFinish

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Decidable
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R24SingletonFinish
import DGamma.L2R53Publisher
import DGamma.L2R56TrueCallback
import DGamma.L2R60PublisherOpenedPayload

%default total
%unbound_implicits off

||| Take the callback's actual outcome ONCE. Both native registry legs
||| instantiate the resulting raw rule with that SAME captured payload;
||| no equality between independently typed undo closures is needed.
export
0 sharedTrueFinish : (payload : Fiber Nat Bool (\_ => Unit) Unit String **
  ((actor : Nat) -> (cells : Registry Nat Bool (\_ => Unit) Unit String) ->
   (0 opened : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} actor cells = Just (publisherOpenedCell True)) ->
   applyAction {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance actor) (MkSystemState () cells) =
     Just (LFinishTag, MkSystemState () (replaceBinding {key = Nat} {value = FiberAt Nat Bool (\_ => Unit) Unit String} @{fst fixtureDictionaries} actor payload cells)),
   lookupBinding {key = Bool} {value = \_ => Unit} @{snd fixtureDictionaries} True (ownedValues (fiberTable payload)) = Just ()))
sharedTrueFinish = case publisherTrueSuccess
  (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (publisherSpec True)
    (ownedValues (fiberTable (publisherOpenedCell True)))) of
  (next ** undo ** (ran, installed, _)) => pack next undo ran installed
  where
    0 pack : (next : LocalState Bool (\_ => Unit) Unit (publisherSpec True)) ->
      (undo : LocalState Bool (\_ => Unit) Unit (publisherSpec True) -> LocalState Bool (\_ => Unit) Unit (publisherSpec True)) ->
      (0 ran : runStepEffect (publishingStep True) NoDepValues
        (MkLocalState () (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (publisherSpec True)
          (ownedValues (fiberTable (publisherOpenedCell True))))) = Right (next, undo)) ->
      (0 installed : lookupBinding {key = Bool} {value = \_ => Unit} @{snd fixtureDictionaries} True (ownedValues (localTable next)) = Just ()) ->
      (payload : Fiber Nat Bool (\_ => Unit) Unit String **
        ((actor : Nat) -> (cells : Registry Nat Bool (\_ => Unit) Unit String) ->
         (0 opened : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} actor cells = Just (publisherOpenedCell True)) ->
         applyAction {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LAdvance actor) (MkSystemState () cells) =
           Just (LFinishTag, MkSystemState () (replaceBinding {key = Nat} {value = FiberAt Nat Bool (\_ => Unit) Unit String} @{fst fixtureDictionaries} actor payload cells)),
         lookupBinding {key = Bool} {value = \_ => Unit} @{snd fixtureDictionaries} True (ownedValues (fiberTable payload)) = Just ()))
    pack (MkLocalState () table) undo ran installed =
      (finishPayloadAfterEffect (snd fixtureDictionaries) (publisherOpenedCell True) id EmptyView (MkLocalState () table) undo **
        (\actor, cells, opened => singletonFinishRaw (fst fixtureDictionaries) (snd fixtureDictionaries) actor
          (MkSystemState () cells) (publisherOpenedCell True) (publishingStep True) id EmptyView NoDepValues
          (MkLocalState () table) undo opened Refl Refl ran Refl, installed))
