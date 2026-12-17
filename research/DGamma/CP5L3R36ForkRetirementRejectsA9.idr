module DGamma.CP5L3R36ForkRetirementRejectsA9

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R18FixedBirthEvidence
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33EndReadback
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33SameInputs
import DGamma.CP5L3R35ForkAdmission
import DGamma.CP5L3R35ForkRawImages
import DGamma.CP5L3R36ForwardQueryRetirement
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Negative control at the exact R35 input: its existing retirement
||| mismatch contradicts the new fixed-query theorem under A9, independently
||| of R33's separate all-history-map rejection. No new trace is executed.
public export
0 l3r36ForkRetirementRejectsA9 :
  Not (GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
    (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork)
    (generatedGenerationBijection (DPair.fst l3r33SameInputs)))
l3r36ForkRetirementRejectsA9 a9 = case l3r33EndReadback of
  (_, _, _, _, _, _, _, _, readL, readR, _, _) => inspectLeft _ Refl readL
    (readBit (\row => isInactive (fiberLifecycle row)) _ True readR)
  where
    DecNat : DecEq Nat
    DecNat = %search

    Row : Type
    Row = Fiber Nat Void (const Unit) Unit Void

    0 readBit : (phase : Row -> Bool) -> (observed : Maybe Row) -> (flag : Bool) ->
      map (\row => (fiberParent row, retired row, phase row)) observed = Just (ChildOf 0, flag, True) ->
      map retired observed = Just flag
    readBit _ Nothing _ Refl impossible
    readBit _ (Just _) _ eq = cong (map (fst . snd)) eq

    0 inspectLeft : (observed : Maybe Row) ->
      lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{DecNat} 2 (registry (DPair.fst (l3r21RetainedReach True))) = observed ->
      map (\row => (fiberParent row, retired row, isActive (fiberLifecycle row))) observed = Just (ChildOf 0, False, True) ->
      map retired (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{DecNat} 2 (registry (afterRetire l3r33ActualFork))) = Just True -> Void
    inspectLeft Nothing _ Refl _ impossible
    inspectLeft (Just cell) found readL bitR =
      case trans (sym (trans (cong (map retired) found)
        (readBit (\row => isActive (fiberLifecycle row)) (Just cell) False readL)))
        (trans (l3r36ForwardQueryRetirement (DPair.fst l3r33SameInputs) l3r35ForkAdmission a9 2 5 0 cell
          (trans (cong (lookupCurrentGeneration @{DecNat} 2) (fst (snd (snd (DPair.snd l3r33SameInputs))))) Refl)
          found (cong fst (justInjective readL)) (\vestigial => rejectBits
            (trans (sym (cong Just (vestigialRetired vestigial)))
              (trans (sym (cong (map retired) (vestigialFiberPresent vestigial)))
                (trans (cong (map retired) found) (readBit (\row => isActive (fiberLifecycle row)) (Just cell) False readL))))))
          (trans (cong (\image => map retired (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{DecNat} image (registry (afterRetire l3r33ActualFork))))
            (sym (fst l3r35ForkRawImages))) bitR)) of
              Refl impossible
      where
        0 rejectBits : Just True = Just False -> Void
        rejectBits Refl impossible
