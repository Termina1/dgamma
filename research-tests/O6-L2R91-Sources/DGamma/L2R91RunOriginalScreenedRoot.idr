module DGamma.L2R91RunOriginalScreenedRoot

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R10OrdinalData
import DGamma.L2R72OriginalPacketCut
import DGamma.L2R72PhysicalCut
import DGamma.L2R86RunGuardedRoot
import DGamma.L2R91OriginalCutFreshness
import DGamma.L2R91ExactScreenPermission
import DGamma.L2R91OriginalCutValid

%default total
%unbound_implicits off

||| On a positive screen of the exact old cut, execute its one native
||| Root trial. The actual row exclusion and evaluator acceptance follow
||| from independently derived guards, not from a submitted successful trial.
export
runOriginalScreenedRoot :
  {first, last : SystemState Nat Bool (\_ => Unit) Unit String} -> {run : Transitions first last} ->
  (root : Nat) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) -> (0 old : OriginalPacketCut root comp birth cut) ->
  (0 unique : UniqueRawNameInsertions Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) run) ->
  (0 prior : DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) (beforeActionOccurrence birth)) ->
  (0 positive : DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) comp ordinal prior = True) ->
  Subset (SystemState Nat Bool (\_ => Unit) Unit String) (\early =>
    checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries} (OInsert root Root comp) (cutState cut) = Just (OInsertTag, early))
runOriginalScreenedRoot root comp birth cut old unique prior positive =
  runGuardedRoot (fst fixtureDictionaries) (snd fixtureDictionaries) root comp (cutState cut)
    (originalCutFreshness root comp birth cut old unique)
    (exactScreenPermission (fst fixtureDictionaries) (snd fixtureDictionaries) comp cut prior positive)
    (originalCutValid birth cut old)
