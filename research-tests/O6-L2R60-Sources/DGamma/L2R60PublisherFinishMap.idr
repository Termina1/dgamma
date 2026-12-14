module DGamma.L2R60PublisherFinishMap

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R53Publisher
import DGamma.L2R60OwnerEffectShape

%default total
%unbound_implicits off

||| The actual Table-1 Finish map reads the checked opening cell once.
||| Its publisher stage needs no provider and writes its declared singleton.
export
0 publisherFinishShape : (actor : Nat) -> (key : Bool) ->
  (before : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 found : lookupFiber @{fst fixtureDictionaries} actor (registry before) = Just
    (setFiberLifecycle (freshFiber (publishingRoot key) Root) (Reloading [publishingStep key] id EmptyView))) ->
  OwnerEffectShape actor (partialEffectMapFor (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance actor) LFinishTag before)
publisherFinishShape actor key before found = OverwritesEffect (ownedValues (publisherTable key)) writes
  where
    0 writes : (state : EffectState Nat Bool (\_ => Unit) Unit) ->
      partialEffectMapFor (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance actor) LFinishTag before state =
        Just (setEffectTable @{fst fixtureDictionaries} actor (ownedValues (publisherTable key)) state)
    writes (MkEffectState () rows) = rewrite found in Refl
