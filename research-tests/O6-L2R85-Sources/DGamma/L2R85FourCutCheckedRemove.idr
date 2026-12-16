module DGamma.L2R85FourCutCheckedRemove

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP4ProgressNoDeadlock
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R12PacketContiguity
import DGamma.L2R72RestoredPassage
import DGamma.L2R75NativeSegmentCut
import DGamma.L2R75MixedPacketCut
import DGamma.L2R76FourCutRemoveStep
import DGamma.L2R76FourCutRetired
import DGamma.L2R85CheckedForeignLookup
import DGamma.L2R85RootDiffersFromChild
import DGamma.L2R85CheckedRemoveNoChildren
import DGamma.L2R85RootHasChildFrame

%default total
%unbound_implicits off

||| Produce exactly Child5 Remove at whatever native successor the k=4
||| Root returned. Its actual original Remove authenticates childlessness;
||| the new inactive Root neither replaces Child5 nor adds a child.
export
0 fourCutCheckedRemove :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (cut : MixedPacketCut actual (FS (FS (FS FZ)))) ->
  (inserted : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (0 rootCheck : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
      (segmentState cut) = Just (OInsertTag, inserted)) ->
  (next : SystemState Nat Bool (\_ => Unit) Unit String **
    checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 5) inserted = Just (ORemoveTag, next))
fourCutCheckedRemove actual cut inserted rootCheck = (next **
  checkedFromRaw (fst fixtureDictionaries) (snd fixtureDictionaries) (ORemove 5) inserted next ORemoveTag valid raw)
  where
    next : SystemState Nat Bool (\_ => Unit) Unit String
    next = MkSystemState (worldState inserted) (deleteBinding @{fst fixtureDictionaries} 5 (registry inserted))

    0 valid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} inserted = True
    valid = checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual)))
      (segmentState cut) inserted OInsertTag rootCheck

    0 found : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} 5 (registry inserted) = Just (retireFiber (freshFiber (smallComponent False) (ChildOf 2)))
    found = trans (checkedForeignLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 5
      (OInsert (passageRoot (reachedPassage actual)) Root (passageComponent (reachedPassage actual))) OInsertTag
      (segmentState cut) inserted (\same => rootDiffersFromChild (oldFamily actual) (newFamily actual)
        (reachedPassage actual) (sym same)) rootCheck) (fourCutRetired actual cut)

    0 noChild : hasChild @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String}
      {value = \_ => Unit} 5 (registry inserted) = False
    noChild = trans (rootHasChildFrame (fst fixtureDictionaries) (snd fixtureDictionaries) 5
      (passageRoot (reachedPassage actual)) (passageComponent (reachedPassage actual)) (segmentState cut) inserted rootCheck)
        (checkedRemoveNoChildren (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (segmentState cut) (oldFamily actual 5)
          (fourCutRemoveStep actual cut))

    0 raw : applyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (ORemove 5) inserted = Just (ORemoveTag, next)
    raw = rewrite found in rewrite noChild in Refl
