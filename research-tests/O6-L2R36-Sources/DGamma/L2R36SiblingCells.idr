module DGamma.L2R36SiblingCells

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36LeafLookups
import DGamma.L2R36LeafFinish
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Evidence about each name in the reached registry. Only Child3's
||| lifecycle is allowed to differ from the original pre-Finish endpoint.
public export
record SiblingFinishedCells (0 end : SystemState Nat Bool (\key => Unit) Unit String) where
  constructor MkSiblingFinishedCells
  0 finishedChildCell : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} 3 (registry end) =
    Just (setFiberLifecycle (freshFiber (siblingProgram []) (ChildOf 0)) (Active id EmptyView))
  0 otherFinishedCell : (selected : Nat) -> (0 foreign : Not (selected = 3)) ->
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} selected (registry end) =
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} selected (registry (siblingState 14))

||| The constructor reads the actual checked singleton suffix. Its input
||| lookup frame is at the release boundary, before either lifecycle edge.
export
0 observeSiblingFinish : (before, end : SystemState Nat Bool (\key => Unit) Unit String) ->
  (life : EmptyLeafLife {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) [3] before end) ->
  (0 beforeCells : (n : Nat) ->
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit} @{fst fixtureDictionaries} n
      (registry before) = lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} n (registry (siblingState 14))) ->
  SiblingFinishedCells end
observeSiblingFinish before end life beforeCells = MkSiblingFinishedCells
  (singletonLeafFinishedLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (ChildOf 0)
     (MkCoeffectSpec [] UniqueNil) (beforeCells 3) life)
  (\n, distinct => trans (leafLifeForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) n
    (outside n distinct) life) (beforeCells n))
  where
    0 outside : (n : Nat) -> (0 distinct : Not (n = 3)) -> Elem n [3] -> Void
    outside _ distinct Here = distinct Refl
    outside _ distinct (There later) = absurd later
