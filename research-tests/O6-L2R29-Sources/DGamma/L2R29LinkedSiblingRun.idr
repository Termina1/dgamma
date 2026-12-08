module DGamma.L2R29LinkedSiblingRun

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R28InternalSchedules
import DGamma.L2R28InternalObservations
import DGamma.L2R29ChildSquare
import DGamma.L2R29LicensedRemovalSquare
import DGamma.L2R29RootSuffix
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Native original suffix following the two Remove edges. Its two success
||| equations are those of the original checked R28 root insertions.
export
0 licensedABRootSuffix : RootBirthSuffix (fst fixtureDictionaries) (snd fixtureDictionaries)
  (MoreTransitions (controlScheduleEdge False 3) (MoreTransitions (controlScheduleEdge False 4) NoTransitions))
licensedABRootSuffix = RootSuffixMore 4 (anchorComponent True) OInsertTag Refl
  (MoreTransitions (controlScheduleEdge False 4) NoTransitions)
  (RootSuffixMore 5 (anchorComponent False) OInsertTag Refl NoTransitions RootSuffixEnd)

||| The two paths genuinely share the prefix including both tagged child
||| yields, the real Finish and both Retires. The seam is after that prefix.
public export
0 prefixThroughSiblingRetirements : Transitions (registeredState 0) (controlScheduleState False 1)
prefixThroughSiblingRetirements = appendTransitions commonControlPrefix
  (MoreTransitions (controlScheduleEdge False 0) NoTransitions)

||| Run the derived square, replay the checked two-root suffix at the new
||| physical cut, and link both observations to this very output trace.
||| No alternative edge or terminal equation from R28's B-before-A run
||| is used. Its existing placement certificate is not recast onto this run.
export
0 licensedSiblingReroute : (destination : SystemState Nat Bool (\key => Unit) Unit String **
  run : Transitions (registeredState 0) destination **
  (SameExternalOrchestration (fst fixtureDictionaries) (controlScheduleRun False) run,
   RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (controlScheduleState False 5) destination))
licensedSiblingReroute = complete licensedRemovalSquare
  where
    0 complete : (square : InternalControlSquare Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
      (ORemove 1) (ORemove 2)
      (MoreTransitions (controlScheduleEdge False 1) (MoreTransitions (controlScheduleEdge False 2) NoTransitions))) ->
      (destination : SystemState Nat Bool (\key => Unit) Unit String **
        run : Transitions (registeredState 0) destination **
        (SameExternalOrchestration (fst fixtureDictionaries) (controlScheduleRun False) run,
         RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (controlScheduleState False 5) destination))
    complete square = case replayRootBirthSuffix (fst fixtureDictionaries) (snd fixtureDictionaries)
      (oppositeEnd square) licensedABRootSuffix (squareObservation square)
      (regroupedCutValidFromObservation (oppositeEnd square) (squareObservation square)) of
        MkReplayedRootSuffix end tail external output =>
          (end ** appendTransitions prefixThroughSiblingRetirements
            (MoreTransitions (oppositeFirst square) (MoreTransitions (oppositeSecond square) tail)) **
            (framePairExternalOrderSpike (fst fixtureDictionaries) prefixThroughSiblingRetirements
              (controlScheduleEdge False 1) (controlScheduleEdge False 2)
              (MoreTransitions (controlScheduleEdge False 3) (MoreTransitions (controlScheduleEdge False 4) NoTransitions))
              (oppositeFirst square) (oppositeSecond square) tail
              (sameExternalOrchestrationReflexiveSpike (fst fixtureDictionaries) prefixThroughSiblingRetirements)
              (squarePreservesExternal square) external,
             snapshotIntoExtensional (fst fixtureDictionaries) (controlScheduleState False 5) end output))

||| Relate that same produced run to the original R27 inputs and endpoint.
||| The first leg is R28's checked A-then-B schedule relation, not the
||| unfinished generic Remove/Retire transposition from this shift.
export
0 siblingRerouteFromRegistered : (destination : SystemState Nat Bool (\key => Unit) Unit String **
  run : Transitions (registeredState 0) destination **
  (SameExternalOrchestration (fst fixtureDictionaries) registeredRun run,
   RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (registeredState 12) destination))
siblingRerouteFromRegistered = case licensedSiblingReroute of
  (end ** run ** (external, endpoint)) =>
    (end ** run **
      (sameExternalOrchestrationTransitiveSpike (fst fixtureDictionaries) (controlScheduleExternal False) external,
       MkRegistryExtensional (trans (extensionalWorld (controlScheduleEndpoint False)) (extensionalWorld endpoint))
         (\wanted => trans (extensionalLookup (controlScheduleEndpoint False) wanted) (extensionalLookup endpoint wanted))))
