module DGamma.L2R103CheckOriginalGuards

import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier
import DGamma.L2R10PhaseScan
import DGamma.L2R26WordBirth
import DGamma.L2R72ExactRootCatalogEntry
import DGamma.L2R72ResearchTrail
import DGamma.L2R103RootBirthAt
import DGamma.L2R103OriginalGuardRefusal
import DGamma.L2R103OriginalGuardsPassed
import DGamma.L2R103ResearchTrailAgrees

%default total
%unbound_implicits off

||| Check the discovered occurrence's actual catalog member, then the
||| whole original phase scan. Only erased equations use nativeTrailOfChain.
export
checkOriginalGuards : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> (run : Transitions a z) ->
  DGamma.CP3.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run -> {0 slot : Nat} ->
  (hit : RootBirthAt run slot) ->
  Either (OriginalGuardRefusal ne ke run (locatedActionOrdinal (rootOccurrence hit)))
    (OriginalGuardsPassed ne ke run (locatedActionOrdinal (rootOccurrence hit)))
checkOriginalGuards ne ke run trail hit = against (researchTrail trail) (researchTrailAgrees run trail)
  where
    birthEntry : RootCatalogEntry Nat Bool Unit String (\_ => Unit)
    birthEntry = MkRootCatalogEntry (locatedActionOrdinal (rootOccurrence hit)) (birthRoot hit) (birthComponent hit)

    0 noFalseTrue : False = True -> Void
    noFalseTrue Refl impossible

    checkPhase : (scanned : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
      (0 same : scanned = nativeTrailOfChain run) ->
      (0 forced : ForcedOnTrace ne ke (nativeTrailOfChain run) (locatedActionOrdinal (rootOccurrence hit))) ->
      (flag : Bool) -> (0 read : phaseScanOk ne ke scanned = flag) ->
      Either (OriginalGuardRefusal ne ke run (locatedActionOrdinal (rootOccurrence hit)))
        (OriginalGuardsPassed ne ke run (locatedActionOrdinal (rootOccurrence hit)))
    checkPhase scanned same forced False read = Left (OriginalPhaseVeto forced
      (replace {p = \t => phaseScanOk ne ke t = False} same read))
    checkPhase scanned same forced True read = Right (MkOriginalGuardsPassed forced
      (replace {p = \t => phaseScanOk ne ke t = True} same read))

    checkForce : (scanned : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
      (0 same : scanned = nativeTrailOfChain run) ->
      (classified : ForcedClassificationAt Nat Bool Unit String (\_ => Unit) ne ke scanned birthEntry) ->
      (flag : Bool) -> (0 link : classifierObserved classified = flag) ->
      Either (OriginalGuardRefusal ne ke run (locatedActionOrdinal (rootOccurrence hit)))
        (OriginalGuardsPassed ne ke run (locatedActionOrdinal (rootOccurrence hit)))
    checkForce scanned same classified False link = Left (OriginalNotForced (\forced =>
      noFalseTrue (trans (sym link) (classifierComplete classified
        (replace {p = \t => ForcedOnTrace ne ke t (locatedActionOrdinal (rootOccurrence hit))} (sym same) forced)))))
    checkForce scanned same classified True link = checkPhase scanned same
      (replace {p = \t => ForcedOnTrace ne ke t (locatedActionOrdinal (rootOccurrence hit))} same
        (classifierSound classified link)) (phaseScanOk ne ke scanned) Refl

    assess : (scanned : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
      (0 same : scanned = nativeTrailOfChain run) ->
      (classified : ForcedClassificationAt Nat Bool Unit String (\_ => Unit) ne ke scanned birthEntry) ->
      Either (OriginalGuardRefusal ne ke run (locatedActionOrdinal (rootOccurrence hit)))
        (OriginalGuardsPassed ne ke run (locatedActionOrdinal (rootOccurrence hit)))
    assess scanned same classified = checkForce scanned same classified (classifierObserved classified) Refl

    against : (scanned : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) run) ->
      (0 same : scanned = nativeTrailOfChain run) ->
      Either (OriginalGuardRefusal ne ke run (locatedActionOrdinal (rootOccurrence hit)))
        (OriginalGuardsPassed ne ke run (locatedActionOrdinal (rootOccurrence hit)))
    against scanned same = assess scanned same
      (observeForcedClassification ne ke scanned birthEntry
        (exactRootCatalogEntry scanned (birthRoot hit) (birthComponent hit)
          (locatedActionOrdinal (rootOccurrence hit)) (rootOccurrence hit) Refl))
