module DGamma.L2R20RetireFixture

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

%default total
%unbound_implicits off

||| Reach the actual key-True release boundary: Begin0, Finish0, Retire1,
||| Remove1. The False provider 2 and empty child 3 are still installed.
public export
0 twoRetireReleasePrefix :
  (trail : Transitions (anchorState 0) (anchorState 4) **
    DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trail)
twoRetireReleasePrefix = pack (appendAvailability
  (nativePairTrail (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorState 0) (anchorState 1) (anchorState 2)
    (LBegin 0) (LAdvance 0) LBeginTag LFinishTag (aBegin anchorNative) (aFinish anchorNative))
  (nativePairTrail (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorState 2) (anchorState 3) (anchorState 4)
    (ORetire 1) (ORemove 1) ORetireTag ORemoveTag (aRetire1 anchorNative) (aRemove1 anchorNative)))
  where
    0 pack : {0 trace : Transitions (anchorState 0) (anchorState 4)} ->
      DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace ->
      (actual : Transitions (anchorState 0) (anchorState 4) **
        DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) actual)
    pack {trace} trail = (trace ** trail)

||| Prefix-only domain tests. The authentic Remove1 at 3 is the sole
||| True-key release at every bound at/after this actual four-edge cut.
export
0 twoRetireReleaseReady : ReleaseCompletePrefix Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (anchorComponent True) (snd twoRetireReleasePrefix)
twoRetireReleaseReady = MkReleaseCompletePrefix 3 Refl Refl [Refl, Refl, Refl, Refl] scanned Refl Refl
  where
    0 scanned : (bound : Nat) -> (0 afterPrefix : LTE 4 bound) ->
      scanReleaseOrdinals (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorComponent True) 0 bound
        (snd twoRetireReleasePrefix) = [3]
    scanned (S (S (S (S bound)))) afterPrefix = Refl
    scanned 3 (LTESucc (LTESucc (LTESucc tooShort))) = absurd tooShort
    scanned 2 (LTESucc (LTESucc tooShort)) = absurd tooShort
    scanned 1 (LTESucc tooShort) = absurd tooShort
    scanned 0 tooShort = absurd tooShort

||| Real source capital for the two-edge retirement example. No future
||| target, phase, square or terminal schedule is part of the input.
public export
record TwoRetireSource where
  constructor MkTwoRetireSource
  beforeLateRoot : SystemState Nat Bool (\key => Unit) Unit String
  afterLateRoot : SystemState Nat Bool (\key => Unit) Unit String
  twoOldRetires : Transitions (anchorState 4) beforeLateRoot
  twoOldRun : RetireSpine (fst fixtureDictionaries) (snd fixtureDictionaries) 4 0 2 twoOldRetires
  0 checkedLateRoot4 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (OInsert 4 Root (anchorComponent True)) beforeLateRoot = Just (OInsertTag, afterLateRoot)

||| Three reached edges after the common release: Retire2, Retire3, Root4.
||| Both children still have their original source roles. Child2 declares the
||| other key, so its retirement is not the selected Root4's release.
public export
0 twoRetireSource : TwoRetireSource
twoRetireSource = MkTwoRetireSource oldBefore oldEnd _
  (RetireSnoc (RetireSnoc (RetireEmpty (anchorState 4)) retireTwo) retireThree) Refl
  where
    base : Fiber Nat Bool (\key => Unit) Unit String
    base = freshFiber (smallComponent False) (ChildOf 0)
    oldBefore : SystemState Nat Bool (\key => Unit) Unit String
    oldBefore = MkSystemState () (replaceBinding @{fst fixtureDictionaries} 3 (retireFiber base) (registry (anchorState 5)))
    oldEnd : SystemState Nat Bool (\key => Unit) Unit String
    oldEnd = MkSystemState () (insertBinding @{fst fixtureDictionaries} 4 (freshFiber (anchorComponent True) Root) (registry oldBefore) Refl)
    0 foundTwo : lookupFiber @{fst fixtureDictionaries} (the Nat 2) (registry (anchorState 4)) =
      Just (freshFiber (anchorComponent False) (ChildOf 0))
    foundTwo = Refl
    0 foundThree : lookupFiber @{fst fixtureDictionaries} (the Nat 3) (registry (anchorState 5)) = Just base
    foundThree = Refl
    0 ownerDifferent : Not (the Nat 0 = 4)
    ownerDifferent Refl impossible
    0 twoDifferent : Not (the Nat 2 = 4)
    twoDifferent Refl impossible
    0 threeDifferent : Not (the Nat 3 = 4)
    threeDifferent Refl impossible
    0 retireTwo : ForeignRetire Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 4 0
      (anchorState 4) (anchorState 5)
    retireTwo = MkForeignRetire {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
      {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {root = 4} {owner = 0}
      {source = anchorState 4} {target = anchorState 5} (the Nat 2) (freshFiber (anchorComponent False) (ChildOf 0)) foundTwo Refl
      ownerDifferent twoDifferent Refl (aRetire2 anchorNative)
    0 retireThree : ForeignRetire Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 4 0
      (anchorState 5) oldBefore
    retireThree = MkForeignRetire {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
      {nameEq = fst fixtureDictionaries} {keyEq = snd fixtureDictionaries} {root = 4} {owner = 0}
      {source = anchorState 5} {target = oldBefore} (the Nat 3) base foundThree Refl ownerDifferent threeDifferent Refl Refl

||| Exercise the generic structural producer, not two hard-coded squares.
||| The exact length-two native path has a full phase family at all three
||| reached schedules; neither successor state is a fixture argument.
export
0 twoRetiresNormalized : RetireNormalization Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 4 0 (anchorComponent True) 2 (snd twoRetireReleasePrefix)
  (retireRootSchedule {component = anchorComponent True} (snd twoRetireReleasePrefix) (twoOldRun twoRetireSource)
    (checkedLateRoot4 twoRetireSource) (RetireEmpty (afterLateRoot twoRetireSource)))
twoRetiresNormalized = straightenReleaseRetireRun (fst fixtureDictionaries) (snd fixtureDictionaries) 4 0
  (anchorComponent True) (snd twoRetireReleasePrefix) twoRetireReleaseReady (twoOldRun twoRetireSource)
  (checkedLateRoot4 twoRetireSource) (RetireEmpty (afterLateRoot twoRetireSource))

||| The generic result exposes its actual terminal release placement at 4,
||| including the checked occurrence and its independent anchor equation.
export
0 twoRetireTerminalAtFour : RetireCutPlacement Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 4 (anchorComponent True)
  (retireRootSchedule {component = anchorComponent True} (snd twoRetireReleasePrefix)
    (RetireEmpty (anchorState 4)) (terminalRootCheck twoRetiresNormalized) (terminalRetireRun twoRetiresNormalized)) 4
twoRetireTerminalAtFour = retireNormalizationPlacement twoRetireReleaseReady twoRetiresNormalized

||| The endpoint is not presumed: fold the two actual moves. The checked
||| original birth was at 6 and the final one is located, anchored and free
||| at 4. The terminal full structural phase family is also recoverable.
export
0 twoRetireTerminalEvidence :
  (nativeActionAt 6 (appendTransitions (fst twoRetireReleasePrefix) (appendTransitions (twoOldRetires twoRetireSource)
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True))
      OInsertTag (checkedLateRoot4 twoRetireSource)) NoTransitions))) = Just (OInsert 4 Root (anchorComponent True)),
   locatedActionOrdinal (cutBirth twoRetireTerminalAtFour) = 4,
   RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries)
     (afterLateRoot twoRetireSource) (terminalEnd twoRetiresNormalized),
   RetireSchedulePhaseFamily (fst fixtureDictionaries) (snd fixtureDictionaries)
     (retireRootSchedule {component = anchorComponent True} (snd twoRetireReleasePrefix)
       (RetireEmpty (anchorState 4)) (terminalRootCheck twoRetiresNormalized) (terminalRetireRun twoRetiresNormalized)))
twoRetireTerminalEvidence = (Refl, cutBirthOrdinal twoRetireTerminalAtFour,
  fst (retirePathTerminalFacts (terminalNativePath twoRetiresNormalized)),
  snd (retirePathTerminalFacts (terminalNativePath twoRetiresNormalized)))
