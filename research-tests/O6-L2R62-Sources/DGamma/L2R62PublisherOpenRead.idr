module DGamma.L2R62PublisherOpenRead

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher
import DGamma.L2R60PublisherOpenedPayload
import DGamma.L2R61OwnedBeginRaw

%default total
%unbound_implicits off

||| Read the publisher's actual opened singleton program, retaining the
||| view and accumulator of the real checked Begin at that cut.
export
0 publisherOpenRead : (actor : Nat) -> (key : Bool) ->
  (0 before, opened : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 fresh : lookupFiber @{fst fixtureDictionaries} actor (registry before) = Just (freshFiber (publishingRoot key) Root)) ->
  (0 checked : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (LBegin actor) before = Just (LBeginTag, opened)) ->
  lookupFiber @{fst fixtureDictionaries} actor (registry opened) = Just (publisherOpenedCell key)
publisherOpenRead actor key (MkSystemState () cells) opened fresh checked = replace
  {p = \s => lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} actor (registry s) = Just (publisherOpenedCell key)}
  (cong snd (justInjective (trans (sym (ownedBeginRaw (fst fixtureDictionaries) (snd fixtureDictionaries)
    actor Root (publisherSpec key) [publishingStep key] () cells fresh))
    (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin actor) (MkSystemState () cells) opened LBeginTag checked))))
  (lookupReplacedFiber @{fst fixtureDictionaries} actor (freshFiber (publishingRoot key) Root) (publisherOpenedCell key) cells fresh)
