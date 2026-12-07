module DGamma.L2R21Reached

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R8NativeWords
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R18NativePassage
import DGamma.L2R19IndexedCore
import DGamma.L2R19Root5Passage
import Data.DPair
import Data.Maybe
import Data.Nat
import Decidable.Equality

import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11ClassifierSquare
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R16AnchorSquare
import DGamma.L2R16ProductionBridge
import DGamma.L2R17ExternalWord
import DGamma.L2R17LexMeasure
import DGamma.L2R17LexFixture
import DGamma.L2R17LexNative
import DGamma.L2R17PhaseInterval
import DGamma.L2R18AnchorPassage
import DGamma.L2R18PhaseLexMove
import DGamma.L2R19Hoisted
import DGamma.L2R19PrefixPhases
import DGamma.L2R3ForcedClosure
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R6Phase
import DGamma.L2R7CatalogBirth
import DGamma.L2R9OrdinalScan
import Data.Bool
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Vect
import Decidable.Decidable
import Decidable.Equality.Core
import Prelude.EqOrd
import Prelude.Num

import DGamma.L2R19PhaseStructure
import DGamma.L2R20Frontier

import DGamma.L2R20ReleaseBarrier

import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireScans
import DGamma.L2R20RetireNormalize

import DGamma.CP5ActorLifecycleOnlyExtended
import DGamma.L2R3Attached
import DGamma.L2R3AttachedGap
import DGamma.L2R18HistoryCut
import DGamma.L2R20RetireFixture
import DGamma.L2R21Episode
import DGamma.L2R21Grammar
import DGamma.L2R21Terminal

%default total
%unbound_implicits off

||| The previously checked four edges do have an actual opening: actor0 is
||| fresh at cut0 and executes Begin0. The pool of children itself is seeded;
||| this is not a trace from an empty registry or evidence of earlier births.
public export
0 reachedReleaseEpisode : ReleaseEpisode Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (anchorComponent True) (anchorState 0) (anchorState 4)
reachedReleaseEpisode = MkReleaseEpisode (anchorState 0) (anchorState 1) (anchorState 3) NoTransitions
  (MkBeginStep (aBegin anchorNative))
  (MoreTransitions finish (MoreTransitions retire NoTransitions)) (the Nat 1)
  (retireFiber (freshFiber (anchorComponent True) (ChildOf 0))) True (aRemove1 anchorNative)
  NoLifecycleByEnd
  (ExtendedLifecycleStep finish (MoreTransitions retire NoTransitions) Refl Refl
    (ExtendedChildRetireStep retire NoTransitions 1 (freshFiber (anchorComponent True) (ChildOf 0))
      Refl Refl Refl ExtendedLifecycleEnd))
  (EarlierLifeHere finish (MoreTransitions retire NoTransitions) Refl Refl)
  (InstalledStep (LAdvance 0) LFinishTag (aFinish anchorNative) (MoreTransitions retire NoTransitions) Refl
    (InstalledStep (ORetire 1) ORetireTag (aRetire1 anchorNative) NoTransitions Refl (InstalledEnd Refl)))
  Refl Refl Here Here
  where
    0 finish : Transition (anchorState 1) (anchorState 2)
    finish = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 0) LFinishTag (aFinish anchorNative)
    0 retire : Transition (anchorState 2) (anchorState 3)
    retire = Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 1) ORetireTag (aRetire1 anchorNative)

||| The native two-passage path now has an actual PlacedBundle endpoint.
||| Both later retirements are foreign to moving Root4, not to their owner0.
public export
0 reachedPlacedAtFour : PlacedBundle Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
  (retireRootSchedule {component = anchorComponent True} (snd twoRetireReleasePrefix)
    (RetireEmpty (anchorState 4)) (terminalRootCheck twoRetiresNormalized) (terminalRetireRun twoRetiresNormalized)) 4
reachedPlacedAtFour = retireTerminalPlaced reachedReleaseEpisode twoRetireReleaseReady twoRetiresNormalized Refl

||| Original episode boundary is the same Remove1. The original suffix is
||| not manufactured by changing an indexed word: it is the very spine and
||| checked late birth fed to the normalizer.
public export
0 reachedOriginalBlock : LocatedOpenEpisodeBlockAttached Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0
  (appendTransitions (fst twoRetireReleasePrefix) (appendTransitions (twoOldRetires twoRetireSource)
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True))
      OInsertTag (checkedLateRoot4 twoRetireSource)) NoTransitions)))
reachedOriginalBlock = originalReleaseBlock reachedReleaseEpisode suffix
  (NoLifecycleByStep _ _ (\life, _ => absurd life)
    (NoLifecycleByStep _ _ (\life, _ => absurd life)
      (NoLifecycleByStep _ _ (\life, _ => absurd life) NoLifecycleByEnd))) Refl
  where
    0 suffix : Transitions (anchorState 4) (afterLateRoot twoRetireSource)
    suffix = appendTransitions (twoOldRetires twoRetireSource)
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True))
        OInsertTag (checkedLateRoot4 twoRetireSource)) NoTransitions)

||| The same attained index has a member of the frozen CP3 grammar, not
||| merely a same-word native run or a conversion between different traces.
public export
0 reachedProductionMember : DGamma.CP3.AttachedBundleOccurrence Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries)
  (appendTransitions (fst twoRetireReleasePrefix) (MoreTransitions
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True))
      OInsertTag (terminalRootCheck twoRetiresNormalized)) (terminalRetireTrace twoRetiresNormalized)))
  (representativeAction reachedPlacedAtFour) (representativeOrdinal reachedPlacedAtFour)
reachedProductionMember = productionBundleMember (placedMember reachedPlacedAtFour)

||| The terminal trace has no speculative catalog inputs. Derive its whole
||| catalog from the R20 scan theorem and the actual reached Retire suffix.
public export
0 reachedOnlyRoot : scanRootCatalog 0
  (retireRootSchedule {component = anchorComponent True} (snd twoRetireReleasePrefix)
    (RetireEmpty (anchorState 4)) (terminalRootCheck twoRetiresNormalized) (terminalRetireRun twoRetiresNormalized))
  = [MkRootCatalogEntry 4 4 (anchorComponent True)]
reachedOnlyRoot = fst (retireScheduleScans (snd twoRetireReleasePrefix) twoRetireReleaseReady
  (RetireEmpty (anchorState 4)) (terminalRootCheck twoRetiresNormalized) (terminalRetireRun twoRetiresNormalized))
