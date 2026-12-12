module DGamma.L2R50SiblingContinuation

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Data.Bool
import Data.DPair
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R33EndpointRelation
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R35LeafSuffix
import DGamma.L2R35ObservedOpening
import DGamma.L2R35OriginalNeutralPair
import DGamma.L2R35WholeDiscipline
import DGamma.L2R36SiblingCells
import DGamma.L2R38FinalEndpoint
import DGamma.L2R38Root4Frame
import DGamma.L2R38Root45Cells
import DGamma.L2R39ParentStem
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R45Call
import DGamma.L2R45CallFacts
import DGamma.L2R45Survivor
import DGamma.L2R47Histories
import DGamma.L2R48ActualPlacement
import DGamma.L2R48GenerationTheory
import DGamma.L2R48Inputs

%default total
%unbound_implicits off

||| Prior release-only data. Both routes follow the fixed physical
||| sibling prefix. Their boundary observations precede all later lives.
public export
record SiblingRouteBasis where
  constructor MkSiblingRouteBasis
  0 originalBoundary : SystemState Nat Bool (\key => Unit) Unit String
  0 returnedBoundary : SystemState Nat Bool (\key => Unit) Unit String
  0 originalRelease : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10)) [1,2]
    [(4, anchorComponent True), (5, anchorComponent False)] originalBoundary
  0 returnedRelease : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10)) [2,1]
    [(4, anchorComponent True), (5, anchorComponent False)] returnedBoundary
  0 returnedRoster : LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) 0 (registry (siblingState 10)) [2,1]
  0 baseInputs : SameExternalOrchestration (fst fixtureDictionaries)
    (appendTransitions siblingPrefix (releaseRouteTrace originalRelease))
    (appendTransitions siblingPrefix (releaseRouteTrace returnedRelease))
  0 originalBoundaryCells : (n : Nat) ->
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit} @{fst fixtureDictionaries} n (registry originalBoundary) =
    lookupFiber @{fst fixtureDictionaries} n (registry (siblingState 14))
  0 returnedBoundaryCells : (n : Nat) ->
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit} @{fst fixtureDictionaries} n (registry returnedBoundary) =
    lookupFiber @{fst fixtureDictionaries} n (registry (siblingState 14))

||| Bind the exact original checked route and R44's own computed return
||| before introducing any of the later lifecycle spines.
public export
0 r44SiblingBasis : SiblingRouteBasis
r44SiblingBasis = MkSiblingRouteBasis (siblingState 14) (canonicalDestination siblingReadySource siblingReturned)
  siblingOriginalRoute siblingBARoute returnedReadyRoster actualBaseExternal
  (\n => Refl) canonicalSiblingCutCells

||| Three consecutive checked lives, with their intermediate states
||| produced by the caller's checked edges, on one specified branch.
public export
record SiblingLives (0 start : SystemState Nat Bool (\key => Unit) Unit String) where
  constructor MkSiblingLives
  0 afterChild : SystemState Nat Bool (\key => Unit) Unit String
  0 afterFour : SystemState Nat Bool (\key => Unit) Unit String
  0 afterFive : SystemState Nat Bool (\key => Unit) Unit String
  0 childLife : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [3] start afterChild
  0 fourLife : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] afterChild afterFour
  0 fiveLife : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] afterFour afterFive

||| The physical splice used on each side: no transport across the two
||| different registries and no reassociated whole historical path.
public export
0 extendSiblingBase : {0 cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  (past : Transitions (siblingState 0) cut) -> (lives : SiblingLives cut) ->
  Transitions (siblingState 0) (afterFive lives)
extendSiblingBase past lives = appendTransitions
  (appendTransitions (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives)))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife lives)))
  (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fiveLife lives))

||| Compute the original or returned observations by following its own
||| Finish edges. Only pre-Begin full lookup is received from the caller.
export
0 observeSiblingLives : {0 cut : SystemState Nat Bool (\key => Unit) Unit String} ->
  (lives : SiblingLives cut) ->
  (0 before : (n : Nat) ->
    lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit} @{fst fixtureDictionaries} n (registry cut) =
    lookupFiber @{fst fixtureDictionaries} n (registry (siblingState 14))) ->
  (SiblingFinishedCells (afterChild lives), Root4Frame (afterChild lives) (afterFour lives), Root45Cells (afterFive lives))
observeSiblingLives {cut} lives before = (childCells, fourthFrame, observeRoot5Life fourthFrame (fiveLife lives))
  where
    0 childCells : SiblingFinishedCells (afterChild lives)
    childCells = observeSiblingFinish cut (afterChild lives) (childLife lives) before
    0 fourthFrame : Root4Frame (afterChild lives) (afterFour lives)
    fourthFrame = observeRoot4Life childCells (fourLife lives)

||| Extend the prior literal input equality, keeping all six physical
||| traces independently indexed at each checked Finish.
export
0 literalOnSiblingExtension : (base : SiblingRouteBasis) ->
  (left : SiblingLives (originalBoundary base)) -> (right : SiblingLives (returnedBoundary base)) ->
  SameExternalOrchestration (fst fixtureDictionaries)
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left)
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right)
literalOnSiblingExtension base left right =
  appendCheckedLifeInputs (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendCheckedLifeInputs (fst fixtureDictionaries) (snd fixtureDictionaries)
      (appendCheckedLifeInputs (fst fixtureDictionaries) (snd fixtureDictionaries)
        (baseInputs base) (childLife left) (childLife right)) (fourLife left) (fourLife right)) (fiveLife left) (fiveLife right)

||| Timing is reconstructed at the original final support. The original
||| Root4 and Root5 Finish frames are obtained from the supplied edges,
||| not assumed along with placement.
export
0 placementOnSiblingExtension : (base : SiblingRouteBasis) ->
  (left : SiblingLives (originalBoundary base)) -> (right : SiblingLives (returnedBoundary base)) ->
  CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left) [0,3,4,5]
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left)
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right)
placementOnSiblingExtension base left right = case observeSiblingLives left (originalBoundaryCells base) of
  (childCells, fourFrame, fiveCells) => placementThroughRoutedRoots (originalRelease base) (returnedRelease base) (returnedRoster base)
    (childLife left) (childLife right) (fourLife left) (fourLife right) (fiveLife left) (fiveLife right)
    childCells fourFrame fiveCells

||| One continuation result: endpoint and both withdrawals read out
||| together with the generation tree for that same produced endpoint.
export
0 siblingExtensionEndpoint : (base : SiblingRouteBasis) ->
  (left : SiblingLives (originalBoundary base)) -> (right : SiblingLives (returnedBoundary base)) ->
  (relation : CanonicalEndpointRelation Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left) (afterFive right) **
    (endpointWithdrawnNames relation = [], endpointWithdrawnGenerations relation = [],
     CanonicalRegistrationCorrespondence
       (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left)
       (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right)
       (endpointWithdrawnGenerations relation)))
siblingExtensionEndpoint base left right = case observeSiblingLives left (originalBoundaryCells base) of
  (_, _, originalCells) => case observeSiblingLives right (returnedBoundaryCells base) of
    (_, _, returnedCells) => fromLookups (root45EndpointRelation originalCells returnedCells)
  where
    0 fromLookups : (0 exact : RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (afterFive left) (afterFive right)) ->
      (relation : CanonicalEndpointRelation Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left) (afterFive right) **
        (endpointWithdrawnNames relation = [], endpointWithdrawnGenerations relation = [],
         CanonicalRegistrationCorrespondence
           (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left)
           (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right)
           (endpointWithdrawnGenerations relation)))
    fromLookups agreement =
      (extensionalCanonicalEndpoint (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left) (afterFive right) agreement **
        certify (extensionalWithdrawalLists (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left) (afterFive right) agreement))
      where
        0 certify :
          (endpointWithdrawnNames (extensionalCanonicalEndpoint (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left) (afterFive right) agreement) = [],
           endpointWithdrawnGenerations (extensionalCanonicalEndpoint (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left) (afterFive right) agreement) = []) ->
          (endpointWithdrawnNames (extensionalCanonicalEndpoint (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left) (afterFive right) agreement) = [],
           endpointWithdrawnGenerations (extensionalCanonicalEndpoint (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left) (afterFive right) agreement) = [],
           CanonicalRegistrationCorrespondence
             (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left)
             (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right)
             (endpointWithdrawnGenerations (extensionalCanonicalEndpoint (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left) (afterFive right) agreement)))
        certify (namesEmpty, generationsEmpty) = (namesEmpty, generationsEmpty,
          replace {p = \removed => CanonicalRegistrationCorrespondence
            (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left)
            (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right) removed}
          (sym generationsEmpty) (generationTreeAcrossLiveRoutes siblingPrefix (originalRelease base) (returnedRelease base)
            (childLife left) (childLife right) (fourLife left) (fourLife right) (fiveLife left) (fiveLife right)))

||| Read discipline from one actual release route and its three checked
||| spines. Reassociate only the release/Child3 prefix, at neutral cuts.
export
0 siblingExtensionLicensed : {0 cut : SystemState Nat Bool (\key => Unit) Unit String} -> {removed : List Nat} ->
  (run : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10)) removed
    [(4, anchorComponent True), (5, anchorComponent False)] cut) -> (lives : SiblingLives cut) ->
  RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries)
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace run)) lives)
siblingExtensionLicensed run lives = extendActualDiscipline
  (replace {p = RegistrationDiscipline (finiteSiblingProtocol [Just True, Just False, Nothing]) (fst fixtureDictionaries)}
    (sym (appendTransitionsAssociative siblingPrefix (releaseRouteTrace run) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife lives))))
    (fst (siblingWholeLicense run (childLife lives))))
  (fourLife lives) (fiveLife lives)

||| A nonempty member of the returned continuation family: its first
||| life is the actual checked Child3 from R44's own return. Root4 and
||| Root5 can still vary over their genuine checked Begin/Finish lives.
public export
0 r44AfterActualChild : {0 end4, end5 : SystemState Nat Bool (\key => Unit) Unit String} ->
  (four : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] (earlyApplicationFinal canonicalNeutralFinish) end4) ->
  (five : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] end4 end5) ->
  SiblingLives (returnedBoundary r44SiblingBasis)
r44AfterActualChild {end4} {end5} four five =
  MkSiblingLives (earlyApplicationFinal canonicalNeutralFinish) end4 end5 canonicalNeutralLife four five

||| On the R44-selected, nonempty Child3 extension, actually derive
||| original-indexed placement for still-independent checked root lives.
export
0 placementAfterActualReturnedChild : (left : SiblingLives (originalBoundary r44SiblingBasis)) ->
  {0 end4, end5 : SystemState Nat Bool (\key => Unit) Unit String} ->
  (four : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [4] (earlyApplicationFinal canonicalNeutralFinish) end4) ->
  (five : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5] end4 end5) ->
  CanonicalInputPlacement Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) (afterFive left) [0,3,4,5]
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease r44SiblingBasis))) left)
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease r44SiblingBasis))) (r44AfterActualChild four five))
placementAfterActualReturnedChild left four five = placementOnSiblingExtension r44SiblingBasis left (r44AfterActualChild four five)
