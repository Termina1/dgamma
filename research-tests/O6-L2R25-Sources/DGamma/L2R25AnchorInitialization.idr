module DGamma.L2R25AnchorInitialization

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R8NativeWords
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R24SourcePremises
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R19Root5Passage
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrail
import DGamma.L2R19PrefixFixtures
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorSegments
import DGamma.L2R18AnchorPassage
import DGamma.L2R18NativePassage
import DGamma.L2R11ClassifierSquare
import DGamma.L2R16AnchorSquare
import DGamma.L2R16ProductionBridge
import DGamma.L2R23ChainWord
import DGamma.L2R23SelectedPhase
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Literal construction order of the old seeded registry. These are
||| candidate snapshots, not yet proof that the four actions can fire.
public export
initializerState : Nat -> SystemState Nat Bool (\key => Unit) Unit String
initializerState 0 = MkSystemState () emptyContext
initializerState 1 = MkSystemState ()
  (insertBinding @{fst fixtureDictionaries} 0 (freshFiber (smallComponent False) Root) emptyContext Refl)
initializerState 2 = MkSystemState ()
  (insertBinding @{fst fixtureDictionaries} 3 (freshFiber (smallComponent False) (ChildOf 0)) (insertBinding @{fst fixtureDictionaries} 0 (freshFiber (smallComponent False) Root) emptyContext Refl) Refl)
initializerState 3 = MkSystemState ()
  (insertBinding @{fst fixtureDictionaries} 2 (freshFiber (anchorComponent False) (ChildOf 0)) (insertBinding @{fst fixtureDictionaries} 3 (freshFiber (smallComponent False) (ChildOf 0))
    (insertBinding @{fst fixtureDictionaries} 0 (freshFiber (smallComponent False) Root) emptyContext Refl) Refl) Refl)
initializerState _ = anchorState 0

export
0 rawInitRoot : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
  (OInsert 0 Root (smallComponent False)) (initializerState 0) = Just (OInsertTag, initializerState 1)
rawInitRoot = Refl

export
0 rawInitChild3 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
  (OInsert 3 (ChildOf 0) (smallComponent False)) (initializerState 1) = Just (OInsertTag, initializerState 2)
rawInitChild3 = Refl

export
0 rawInitChild2 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
  (OInsert 2 (ChildOf 0) (anchorComponent False)) (initializerState 2) = Just (OInsertTag, initializerState 3)
rawInitChild2 = Refl

export
0 rawInitChild1 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
  (OInsert 1 (ChildOf 0) (anchorComponent True)) (initializerState 3) = Just (OInsertTag, anchorState 0)
rawInitChild1 = Refl

||| The exact literal four native edges, ending at the *same* anchorState
||| 0 used by the sealed old frontier. No runtime snapshot equality cast.
export
0 rawAnchorInitializer : Transitions (initializerState 0) (anchorState 0)
rawAnchorInitializer = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
  (OInsert 0 Root (smallComponent False)) OInsertTag rawInitRoot)
  (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert 3 (ChildOf 0) (smallComponent False)) OInsertTag rawInitChild3)
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
      (OInsert 2 (ChildOf 0) (anchorComponent False)) OInsertTag rawInitChild2)
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
        (OInsert 1 (ChildOf 0) (anchorComponent True)) OInsertTag rawInitChild1) NoTransitions)))

export
0 rawAnchorInitializerAligned : AlignedTransitions Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) rawAnchorInitializer
rawAnchorInitializerAligned = AlignedStep (OInsert 0 Root (smallComponent False)) OInsertTag rawInitRoot _
  (AlignedStep (OInsert 3 (ChildOf 0) (smallComponent False)) OInsertTag rawInitChild3 _
    (AlignedStep (OInsert 2 (ChildOf 0) (anchorComponent False)) OInsertTag rawInitChild2 _
      (AlignedStep (OInsert 1 (ChildOf 0) (anchorComponent True)) OInsertTag rawInitChild1 _ AlignedEnd)))

||| This is from-empty reachability of the seeded *state*, not a claim
||| about complete provenance, phases, or the old frontier theorem on
||| the augmented trace.
export
0 rawSeedReachedFromEmpty : ReachedFromEmpty Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorState 0)
rawSeedReachedFromEmpty = MkReachedFromEmpty (initializerState 0) rawAnchorInitializer rawAnchorInitializerAligned Refl Refl

||| No protocol can license Child3 at this literal first child cut. Its
||| parent is the actual fresh uninstalled root with empty component program.
export
0 firstLiteralChildUnlicensed : (protocol : RegistrationProtocol Bool (\key => Unit) Unit String) ->
  Not (ParentRegistrationYield protocol (fst fixtureDictionaries) 0 (smallComponent False) (initializerState 1))
firstLiteralChildUnlicensed protocol yield = disallow (parentFiberAtYield yield) (parentFoundAtYield yield) (sourceStep yield)
  (sourceBelongsToProgram yield)
  where
    0 disallow : (fiber : Fiber Nat Bool (\key => Unit) Unit String) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} 0 (registry (initializerState 1)) = Just fiber) ->
      (step : StepEffect Bool (\key => Unit) Unit String (dependencies (componentDependencies (fiberComponent fiber)))
        (componentProvisions (fiberComponent fiber))) ->
      (0 sourceItem : Elem step (componentProgram (fiberComponent fiber))) -> Void
    disallow _ Refl step sourceItem = absurd sourceItem

||| The deficiency is at the literal Child3 allocation, before any cut
||| of the old frontier. Thus raw reachability cannot imply discipline.
export
0 rawInitializerNotDisciplined : (protocol : RegistrationProtocol Bool (\key => Unit) Unit String) ->
  Not (RegistrationDiscipline protocol (fst fixtureDictionaries) rawAnchorInitializer)
rawInitializerNotDisciplined protocol
  (RegistrationDisciplineStep _ _ _ (RegistrationDisciplineStep _ _ (license, _) _)) = firstLiteralChildUnlicensed protocol license

||| A literal augmented native trace from empty. This only appends checked
||| actions. It deliberately does not inherit the OLD source premises,
||| catalog/earlier-placement facts or checked negation at shifted ordinals.
export
0 rawAugmentedFrontier : Transitions (initializerState 0) (root5EarlyState True)
rawAugmentedFrontier = appendTransitions rawAnchorInitializer (fst root5Advanced)

||| Native absolute coordinates on the augmented raw trace. The two old
||| births physically shift by four; this predicts nothing about anchors.
public export
initializerBirthSlot : Nat -> Nat
initializerBirthSlot 0 = 0
initializerBirthSlot 1 = 3
initializerBirthSlot 2 = 2
initializerBirthSlot 3 = 1
initializerBirthSlot 4 = 10
initializerBirthSlot 5 = 11
initializerBirthSlot _ = 0

export
0 augmentedBirthPhysicalSlot : (selected, slot : Nat) ->
  (0 actual : rawInsertionNameAt Nat Bool Unit String (\key => Unit) slot rawAugmentedFrontier = Just selected) ->
  slot = initializerBirthSlot selected
augmentedBirthPhysicalSlot selected Z actual = case actual of Refl => Refl
augmentedBirthPhysicalSlot selected (S Z) actual = case actual of Refl => Refl
augmentedBirthPhysicalSlot selected (S (S Z)) actual = case actual of Refl => Refl
augmentedBirthPhysicalSlot selected (S (S (S Z))) actual = case actual of Refl => Refl
augmentedBirthPhysicalSlot selected (S (S (S (S old)))) actual = case frontierBirthChoices selected old actual of
  Left (ordinal, actor) => rewrite ordinal in rewrite actor in Refl
  Right (ordinal, actor) => rewrite ordinal in rewrite actor in Refl

||| All six births on the actual augmented *raw* trace, including the
||| four initializer names. No guarded Boolean or assumed duplicate check.
export
0 rawAugmentedUniqueBirths : UniqueRawNameInsertions Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) rawAugmentedFrontier
rawAugmentedUniqueBirths = MkUniqueRawNameInsertions
  (\selected, leftParent, rightParent, leftComponent, rightComponent, left, right =>
    trans (augmentedBirthPhysicalSlot selected (locatedActionOrdinal left)
      (rawInsertionNameAtLocated Nat Bool Unit String (\key => Unit) rawAugmentedFrontier selected leftParent leftComponent left))
      (sym (augmentedBirthPhysicalSlot selected (locatedActionOrdinal right)
        (rawInsertionNameAtLocated Nat Bool Unit String (\key => Unit) rawAugmentedFrontier selected rightParent rightComponent right))))

||| Adding the old nine checked actions cannot retroactively license the
||| first child birth in this particular augmented raw trace.
export
0 rawAugmentedNotDisciplined : (protocol : RegistrationProtocol Bool (\key => Unit) Unit String) ->
  Not (RegistrationDiscipline protocol (fst fixtureDictionaries) rawAugmentedFrontier)
rawAugmentedNotDisciplined protocol
  (RegistrationDisciplineStep _ _ _ (RegistrationDisciplineStep _ _ (license, _) _)) = firstLiteralChildUnlicensed protocol license

||| A complete, independently reified WHOLE trail from the empty state;
||| the old R24 trail remains a literal suffix, not a respecified source.
export
0 rawAugmentedTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) rawAugmentedFrontier
rawAugmentedTrail = appendAvailability (reify rawAnchorInitializer) (snd root5Advanced)
  where
    0 reify : {first, last : SystemState Nat Bool (\key => Unit) Unit String} -> (trace : Transitions first last) ->
      DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace
    reify {first} NoTransitions = DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd first
    reify {first} (MoreTransitions step rest) = DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep first step rest (reify rest)

||| The additional root is real: rebuilding the whole catalog from empty
||| is not the same proof problem as shifting the two old ordinal literals.
export
0 rawAugmentedCatalog : scanRootCatalog 0 rawAugmentedTrail =
  [MkRootCatalogEntry 0 0 (smallComponent False), MkRootCatalogEntry 10 4 (anchorComponent True), MkRootCatalogEntry 11 5 (anchorComponent False)]
rawAugmentedCatalog = trans (catalogFromNativeLabels 0 rawAugmentedTrail)
  (trans (cong (labelCatalog 0) (trailChainWord rawAugmentedTrail))
    (trans (cong (labelCatalog 0) (chainWordAppend rawAnchorInitializer (fst root5Advanced)))
      (cong (\tail => labelCatalog 0 (chainWord rawAnchorInitializer ++ tail)) oldWord)))
  where
    0 oldWord : chainWord (fst root5Advanced) = [LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2, ORemove 2,
      OInsert 4 Root (anchorComponent True), OInsert 5 Root (anchorComponent False), ORetire 3]
    oldWord = Refl

||| These are actual scanner observations, not a transport of the old
||| phase/front hypothesis. In particular root0 has no forcing anchor.
export
0 rawAugmentedAnchors :
  (anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) rawAugmentedTrail 0 = Nothing,
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) rawAugmentedTrail 10 = Just 8,
   anchorOf (fst fixtureDictionaries) (snd fixtureDictionaries) rawAugmentedTrail 11 = Just 10)
rawAugmentedAnchors = (Refl, Refl, Refl)
