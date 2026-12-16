module DGamma.L2R29OldTerminal

import Builtin
import Prelude.Basics
import Prelude.Types
import Control.WellFounded
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6IterationObligations
import DGamma.L2R6FrontNormal
import DGamma.L2R6Anchors
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R27Native
import DGamma.L2R27Source
import DGamma.L2R28IntervalObstruction
import DGamma.L2R29Survivor
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact unchanged old result, at the registered trace. Scalar-zero old
||| iterations exist; all their terminal words lack a required Root5 phase.
export
0 registeredDeniesOldTerminal : Not (PhaseIterationResult Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail)
registeredDeniesOldTerminal result =
  case bothRawSwapsLackPhase (iterationTrail result)
    (registeredEveryZeroWord (finiteIteration result) (iterationDistanceZero result)) of
    (member, forced, missing) => missing (iterationPhases result
      (MkRootCatalogEntry 11 5 (anchorComponent False)) member forced)

||| Exact old source-specific function type. All source premises are supplied
||| on the licensed origin; accessibility is ordinary Nat well-foundedness.
export
0 registeredDeniesOldIteration : Not (GeneralDistanceIteration (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail)
registeredDeniesOldIteration produce = registeredDeniesOldTerminal
  (produce (fst (snd registeredValidity))
    (MkFrontNormal True (cong fst registeredSourceBits) Refl)
    (MkForcedRootNeverRetired True (cong snd registeredSourceBits) Refl)
    (\entry, member, forced => registeredPhases entry member forced)
    (wellFounded {rel = LT} (totalDistance (fst fixtureDictionaries) (snd fixtureDictionaries) registeredTrail)))
