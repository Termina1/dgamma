module DGamma.L2R38AppendRootTiming

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R33ActivationPlacement
import DGamma.L2R33AppendedLocations
import DGamma.L2R33LocatedPrefix
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35AppendedRootPlacement
import DGamma.L2R35LeafSuffix
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Any root birth in the extended trace is still at its exact old
||| cut. In particular earliest available and actual freshness persist.
export
0 rootBirthAfterLeaf : {0 aCut, bCut, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> {0 order : List Nat} ->
  (past : Transitions (siblingState 0) bCut) ->
  (0 before : CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
    (snd fixtureDictionaries) aCut order original past) -> {0 roster : List Nat} ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) roster bCut bEnd) ->
  {root : Nat} -> {component : Component Bool (\key => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root component)
    (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))) ->
  (EarliestAvailableRootBirth Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
      (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)) root component birth,
   lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
     @{fst fixtureDictionaries} root (registry (actionBeforeState birth)) = Nothing)
rootBirthAfterLeaf past before life birth = keep (rootBeforeLeafTail (fst fixtureDictionaries) (snd fixtureDictionaries) past life birth)
  where
    0 keep : (old : NativePrefixLocation past {tail = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life} birth) ->
      (EarliestAvailableRootBirth Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
        (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)) root component birth,
       lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
         @{fst fixtureDictionaries} root (registry (actionBeforeState birth)) = Nothing)
    keep old = case rootGenerationEarliestAvailable before (prefixLocatedAction birth old) of
      MkEarliestAvailableRootBirth tape available earlier =>
        (MkEarliestAvailableRootBirth tape available earlier, rootGenerationFresh before (prefixLocatedAction birth old))

||| Old own life uses the old strict order. A checked new own-life edge
||| is at or after the append cut, strictly after the actual root birth.
export
0 rootBeforeLifeAfterLeaf : {0 aCut, bCut, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  {0 original : Transitions (siblingState 0) aCut} -> {0 order : List Nat} ->
  (past : Transitions (siblingState 0) bCut) ->
  (0 before : CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
    (snd fixtureDictionaries) aCut order original past) -> {0 roster : List Nat} ->
  (extra : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) roster bCut bEnd) ->
  {root : Nat} -> {component : Component Bool (\key => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root component)
    (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) extra))) ->
  {action : Action Nat Bool (\key => Unit) Unit String} ->
  (life : LocatedActionOccurrence action
    (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) extra))) ->
  isLifecycleAction action = True -> actionOwner action = root ->
  LT (locatedActionOrdinal birth) (locatedActionOrdinal life)
rootBeforeLifeAfterLeaf past before extra birth life actorLife owner =
  case classifyNativeAppend past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) extra) life of
    Left old => rootGenerationBeforeOwnLifecycle before (prefixLocatedAction birth priorBirth)
      (prefixLocatedAction life old) actorLife owner
    Right new => transitive (prefixLocationBound birth priorBirth) new
  where
    0 priorBirth : NativePrefixLocation past {tail = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) extra} birth
    priorBirth = rootBeforeLeafTail (fst fixtureDictionaries) (snd fixtureDictionaries) past extra birth
