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
