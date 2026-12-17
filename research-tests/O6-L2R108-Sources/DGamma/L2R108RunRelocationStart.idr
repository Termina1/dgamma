module DGamma.L2R108RunRelocationStart

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import DGamma.L2R108OldSlots
import DGamma.L2R108NativeDecisions
import DGamma.L2R108ChosenSpineRefusal
import DGamma.L2R108OriginalCells
import DGamma.L2R108OriginalCheckedCells
import DGamma.L2R108ReadCutPacket
import DGamma.L2R108PacketCutGuards
import DGamma.L2R108DeriveCutGuards
import DGamma.L2R108EarlyRoot
import DGamma.L2R108RunEarlyRoot
import DGamma.L2R108EmptyPayload
import DGamma.L2R108ChosenChildFrame
import DGamma.L2R108RunActualChild
import DGamma.L2R108RestoredChildAt
import DGamma.L2R108RelocationStart

%default total
%unbound_implicits off

||| Real original shape refusal or one early Root and one restored Child,
||| with native checks on the two states actually returned by the evaluators.
export
runRelocationStart : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  (owner, child : name) -> {root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} ->
  (0 initialValid : registryWellFormed @{initialName} @{initialKey} a = True) ->
  (0 unique : UniqueRawNameInsertions name key world error value initialName initialKey tape) ->
  Either (ChosenSpineRefusal owner child oldSlots (cutSuffix cut))
    (RelocationStart (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth)))
      owner child root moving cut prior)
runRelocationStart {name} {key} {world} {error} {value} owner child {root} {moving} birth cut prior
    {initialName} {initialKey} initialValid unique =
  case readCutPacket owner child cut of
    Left refusal => Left refusal
    Right (cells, checked) => Right (start cells checked)
  where
    0 authorize : (0 orig : OriginalCells owner child (cutSuffix cut)) ->
      (0 checked : OriginalCheckedCells owner child (cutSuffix cut)) ->
      PacketCutGuards (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth)))
        owner child root moving cut prior
    authorize orig checked = deriveCutGuards birth cut prior {initialName} {initialKey} initialValid unique orig checked

    restore : {0 source, last : SystemState name key value world error} -> {0 core : Transitions source last} ->
      (orig : OriginalCheckedCells owner child core) ->
      (early : EarlyRoot (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth))) root moving source) ->
      (0 notOwner : Not (root = owner)) -> (0 notChild : Not (root = child)) ->
      RestoredChildAt owner child root moving (fst (nativeDecisions (locatedTransition birth)))
        (snd (nativeDecisions (locatedTransition birth))) core early
    restore (FiveChecked src born _ _ _ _ ins begin finish retire remove comp empty label original _ _ _ _) early notOwner notChild =
      case runActualChild (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth)))
          (fst (nativeDecisions ins)) (snd (nativeDecisions ins)) owner child root moving comp src born (earlyState early)
          notChild notOwner empty original (earlyChecked early) of
        Element reached observed => RestoredOnEarly ins comp label reached (fst observed) (fst (snd observed)) (snd (snd observed))

    atEarly : (orig : OriginalCells owner child (cutSuffix cut)) ->
      (checked : OriginalCheckedCells owner child (cutSuffix cut)) ->
      (0 auth : PacketCutGuards (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth)))
        owner child root moving cut prior) ->
      (early : EarlyRoot (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth))) root moving (cutState cut)) ->
      RelocationStart (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth)))
        owner child root moving cut prior
    atEarly orig checked auth early = ReachedRelocationStart orig checked auth early
      (restore checked early (rootNotOwner auth) (rootNotChild auth))

    start : (orig : OriginalCells owner child (cutSuffix cut)) -> (checked : OriginalCheckedCells owner child (cutSuffix cut)) ->
      RelocationStart (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth)))
        owner child root moving cut prior
    start orig checked = atEarly orig checked (authorize orig checked)
      (runEarlyRoot (fst (nativeDecisions (locatedTransition birth))) (snd (nativeDecisions (locatedTransition birth)))
        root moving cut {prior} (authorize orig checked))
