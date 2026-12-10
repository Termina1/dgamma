module DGamma.L2R38AppendPlacement

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36ChildSplice
import DGamma.L2R36InputCursor
import DGamma.L2R38ExactAppend
import DGamma.L2R38AppendChildTiming
import DGamma.L2R38AppendRootTiming
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift genuine placement relative to the actual extended ORIGINAL.
||| The only local compatibility proof is a read-back of each occupied
||| child from that original suffix; nothing about the reached terminal
||| may be substituted for its supportState.
export
0 placementThroughLeafFrame : {0 aCut, bCut : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> {0 actor : Nat} -> {0 order : List Nat} ->
  (past : Transitions (siblingState 0) bCut) ->
  (0 before : CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
    (snd fixtureDictionaries) aCut order original past) ->
  (step : PhysicalLeafAppend actor original past) ->
  (0 childBack : (n, parent : Nat) -> (fiber : Fiber Nat Bool (\k => Unit) Unit String) ->
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} n (registry (afterOriginalLeaf step)) = Just fiber ->
    fiberParent fiber = ChildOf parent ->
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
      @{fst fixtureDictionaries} n (registry aCut) = Just fiber) ->
  CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (afterOriginalLeaf step) order
    (appendTransitions original (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (originalLeaf step)))
    (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf step)))
placementThroughLeafFrame past before step childBack = MkCanonicalInputPlacement
  (exactCursorSharedInputs (appendedExact step))
  (\birth => fst (rootBirthAfterLeaf past before (reachedLeaf step) birth))
  (\birth => snd (rootBirthAfterLeaf past before (reachedLeaf step) birth))
  (\birth, life, lifecycle, owner => rootBeforeLifeAfterLeaf past before (reachedLeaf step) birth life lifecycle owner)
  (\n, parent, member, fiber, found, declared => appendSurvivingChildTiming past
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (reachedLeaf step))
    (childGenerationBeforeOwnLifecycle before n parent member fiber (childBack n parent fiber found declared) declared))
