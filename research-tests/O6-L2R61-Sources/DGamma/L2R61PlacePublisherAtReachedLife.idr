module DGamma.L2R61PlacePublisherAtReachedLife

import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher
import DGamma.L2R60PhysicalLifeCut
import DGamma.L2R61PublisherCutPlacement
import DGamma.L2R61LocatedLifeAtOffset

%default total
%unbound_implicits off

||| Join physical timings already obtained from the native root birth and
||| the checked life cut. The result retains their strict order and tags.
export
0 placePublisherAtReachedLife : {first, mid, last : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {actor : Nat} -> {key : Bool} -> {0 birthAt, base, offset : Nat} ->
  (past : Transitions first mid) -> {tail : Transitions mid last} ->
  (cut : PhysicalLifeCut (fst fixtureDictionaries) (snd fixtureDictionaries) actor tail) ->
  (birth : LocatedActionOccurrence (OInsert actor Root (publishingRoot key)) (appendTransitions past tail)) ->
  (0 earliest : EarliestAvailableRootBirth Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions past tail) actor (publishingRoot key) birth) ->
  (0 fresh : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} actor (registry (actionBeforeState birth)) = Nothing) ->
  (0 bornAt : locatedActionOrdinal birth = birthAt) ->
  (0 pastCount : transitionCount past = base) -> (0 cutCount : transitionCount (lifeBefore cut) = offset) ->
  (0 order : LT birthAt (base + offset)) ->
  PublisherCutPlacement (appendTransitions past tail) actor key birthAt (base + offset)
placePublisherAtReachedLife {birthAt} past cut birth earliest fresh bornAt pastCount cutCount order =
  case locatedLifeAtOffset past cut pastCount cutCount of
    (began ** finished ** (beginAt, finishAt)) => MkPublisherCutPlacement birth began finished earliest fresh bornAt beginAt finishAt
      (replace {p = \source => LT source (locatedActionOrdinal began)} (sym bornAt)
        (replace {p = LT birthAt} (sym beginAt) order))
