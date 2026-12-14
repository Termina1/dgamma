module DGamma.L2R59PublisherActivityThroughChild

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory

import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R35LeafSuffix
import DGamma.L2R57ChildLife
import DGamma.L2R59ForeignSupportedStep

%default total
%unbound_implicits off

||| Carry a pre-existing publisher activity bit through both actual Child3
||| edges. Inspect the literal checked singleton life, not an arbitrary
||| route, and do not infer activity from the absence of a later owner step.
export
0 activityThroughChildLife : {0 cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (publisher : Nat) -> (0 foreign : Not (publisher = 3)) -> (life : ChildThreeLife cut) ->
  supportedActiveAt @{fst fixtureDictionaries} publisher (childReached life) =
  supportedActiveAt @{fst fixtureDictionaries} publisher cut
activityThroughChildLife publisher foreign life = atCheckedPair
  (fst fixtureDictionaries) (snd fixtureDictionaries) publisher (childPair life) foreign
  where
    0 atCheckedPair : {name, key, world, error : Type} -> {value : key -> Type} ->
      (ne : DecEq name) -> (ke : DecEq key) -> (selected : name) -> {0 who : name} ->
      {0 first, end : SystemState name key value world error} ->
      (pair : EmptyLeafLife ne ke [who] first end) -> (0 different : Not (selected = who)) ->
      supportedActiveAt @{ne} selected end = supportedActiveAt @{ne} selected first
    atCheckedPair {name} {key} {world} {error} {value} ne ke selected {first}
      (LeafLifeThen {opened} {finished} actor began finishedCheck trailing) different =
        trans (atEmpty trailing)
          (trans (checkedForeignKeepsActivity ne ke selected (LAdvance actor) different opened finished LFinishTag finishedCheck)
            (checkedForeignKeepsActivity ne ke selected (LBegin actor) different first opened LBeginTag began))
      where
        0 atEmpty : {0 last : SystemState name key value world error} ->
          EmptyLeafLife ne ke [] finished last ->
          supportedActiveAt @{ne} selected last = supportedActiveAt @{ne} selected finished
        atEmpty LeafLifeDone = Refl
