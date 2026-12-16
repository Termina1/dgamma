module DGamma.L2R101AdvanceChildLookup

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R6ForcedScan
import DGamma.L2R85CheckedBeginOwner
import DGamma.L2R93CheckedChildBirthLookup
import DGamma.L2R93CheckedChildRetireLookup
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93ForeignPacketLookup
import DGamma.L2R95NativeLookupObservation
import DGamma.L2R101ChildFrameStep
import DGamma.L2R101ChildLookup
import DGamma.L2R101ChildMark
import DGamma.L2R101ControlSourceReads
import DGamma.L2R101EmptyRemoveGuard

%default total
%unbound_implicits off

||| At one actual checked cell, read the source, justify its release
||| guard, and advance the Child5 lookup invariant to its checked target.
export
0 advanceChildLookup : (ne, obs : DecEq Nat) -> (ke, scanKey : DecEq Bool) ->
  (seed, child : Component Bool (\_ => Unit) Unit String) -> (0 empty : EmptyChildPayload child) ->
  (before, after : SystemState Nat Bool (\_ => Unit) Unit String) ->
  {0 mark, next : ChildMark} -> {0 action : Action Nat Bool (\_ => Unit) Unit String} -> {0 tag : RuleTag} ->
  (0 planned : ChildFrameStep child mark (action, tag) next) -> (0 resident : ChildLookup obs child mark before) ->
  (0 checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, after)) ->
  (ChildLookup obs child next after, ownChildReleaseStep obs scanKey seed before action = False,
    ControlSourceReads obs child before action)
advanceChildLookup ne obs ke scanKey seed child empty before after FrameRoot resident checked = ((), Refl, ())
advanceChildLookup ne obs ke scanKey seed child empty before after FrameBirth resident checked =
  (checkedChildBirthLookup ne obs ke child before after checked, Refl, ())
advanceChildLookup ne obs ke scanKey seed child empty before after FrameBegin resident checked =
  (trans (foreignPacketLookup ne obs ke (LBegin 2) LBeginTag before after (freshFiber child (ChildOf 2)) different checked) resident,
   Refl, (resident, report (checkedBeginOwner ne ke 2 before after checked)))
  where
    0 different : Not (the Nat 5 = 2)
    different Refl impossible

    0 report : (row : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{ne} 2 (registry before) = Just row) ->
      (row : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{obs} 2 (registry before) = Just row)
    report (row ** found) = (row ** trans (nativeLookupObservation obs ne 2 before) found)
advanceChildLookup ne obs ke scanKey seed child empty before after FrameFinish resident checked =
  (trans (foreignPacketLookup ne obs ke (LAdvance 2) LFinishTag before after (freshFiber child (ChildOf 2)) different checked) resident,
   Refl, (resident, owner (lookupFiber @{ne} 2 (registry before)) Refl))
  where
    0 different : Not (the Nat 5 = 2)
    different Refl impossible

    0 owner : (seen : Maybe (Fiber Nat Bool (\_ => Unit) Unit String)) -> (0 found : lookupFiber @{ne} 2 (registry before) = seen) ->
      (row : Fiber Nat Bool (\_ => Unit) Unit String ** lookupFiber @{obs} 2 (registry before) = Just row)
    owner (Just row) found = (row ** trans (nativeLookupObservation obs ne 2 before) found)
    owner Nothing found = absurd (trans (sym refused) (checkedActionProjects ne ke (LAdvance 2) before after LFinishTag checked))
      where
        0 refused : applyAction @{ne} @{ke} (LAdvance 2) before = Nothing
        refused = rewrite found in Refl
advanceChildLookup ne obs ke scanKey seed child empty before after FrameRetire resident checked =
  (checkedChildRetireLookup ne obs ke (freshFiber child (ChildOf 2)) before after
    (trans (nativeLookupObservation ne obs 5 before) resident) checked, Refl, ())
advanceChildLookup ne obs ke scanKey seed child empty before after FrameRemove resident checked =
  ((), emptyRemoveGuard obs scanKey seed child before empty resident, ())
