module DGamma.L2R19Root5Passage

import Builtin
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11ClassifierSquare
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R13TerminalMove
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorSquare
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R16ProductionBridge
import DGamma.L2R17ExternalWord
import DGamma.L2R17LexMeasure
import DGamma.L2R17LexNative
import DGamma.L2R18NativePassage
import DGamma.L2R18AnchorPassage
import DGamma.L2R19Hoisted
import DGamma.L2R19PrefixPhases
import DGamma.L2R2SmallStates
import DGamma.L2R3ForcedClosure
import DGamma.L2R5Extensional
import DGamma.L2R5RootCatalog
import DGamma.L2R6Anchors
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R7CatalogBirth
import DGamma.L2R8NativeWords
import DGamma.L2R9OrdinalScan
import DGamma.Metatheory
import Data.Bool
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Data.Vect
import Decidable.Decidable
import Decidable.Equality
import Decidable.Equality.Core
import Prelude.Basics
import Prelude.EqOrd
import Prelude.Interfaces
import Prelude.Num
import Prelude.Types

%default total
%unbound_implicits off

||| Native snapshots with both releases already completed and Root4
||| installed. True additionally retires child3, not either root.
public export
root5EarlyState : Bool -> SystemState Nat Bool (\key => Unit) Unit String
root5EarlyState False = MkSystemState ()
  (insertBinding @{fst fixtureDictionaries} 5 (freshFiber (anchorComponent False) Root) (registry (anchorState 10)) Refl)
root5EarlyState True = MkSystemState ()
  (replaceBinding @{fst fixtureDictionaries} 3 (retireFiber (freshFiber (smallComponent False) (ChildOf 0)))
    (insertBinding @{fst fixtureDictionaries} 5 (freshFiber (anchorComponent False) Root) (registry (anchorState 10)) Refl))

||| A genuinely different legal crossing at the first crossed frontier:
||| move root5 across Retire3. The two actual new checked edges and the
||| extensional endpoint are computed on this local native square.
public export
0 root5TerminalSquare : ClassifierSquare Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) 5 (anchorComponent False)
  (anchorState 10) (ORetire 3) ORetireTag (anchorState 12)
root5TerminalSquare = MkClassifierSquare (root5EarlyState False) (root5EarlyState True) Refl Refl
  (CrossChildRetire (freshFiber (smallComponent False) (ChildOf 0)) Refl Refl (\same => uninhabited same))
  Refl (MkRegistryExtensional Refl (\wanted => Refl))

||| The seven native prefix edges are shared by both orders and already
||| include the earlier external Root4. Both release intervals end inside.
public export
0 root5SharedPrefix :
  (pre : Transitions (anchorState 0) (anchorState 10) **
    DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) pre)
root5SharedPrefix =
  (appendTransitions (passagePrefix anchorPrimitivePassage)
    (MoreTransitions (passageNewRoot anchorPrimitivePassage) NoTransitions) **
   appendAvailability (anchorSegment 0)
     (DGamma.CP5AvailabilityAwarePlacement.AvailabilityStep (anchorState 6)
       (passageNewRoot anchorPrimitivePassage) NoTransitions
       (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd (anchorState 10))))

||| Reach the new frontier by reusing the authentic prefix, firing Root5
||| earlier, then retiring child3 with the square's exact witness.
public export
0 root5Advanced :
  (trace : Transitions (anchorState 0) (root5EarlyState True) **
    DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace)
root5Advanced = pack (appendAvailability (snd root5SharedPrefix)
  (nativePairTrail (fst fixtureDictionaries) (snd fixtureDictionaries) (anchorState 10)
    (root5EarlyState False) (root5EarlyState True) (OInsert 5 Root (anchorComponent False)) (ORetire 3)
    OInsertTag ORetireTag (earlyChecked root5TerminalSquare) (laterChecked root5TerminalSquare)))
  where
    0 pack : {0 trace : Transitions (anchorState 0) (root5EarlyState True)} ->
      DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace ->
      (actual : Transitions (anchorState 0) (root5EarlyState True) **
        DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) actual)
    pack {trace} trail = (trace ** trail)

||| The complete indexed old/new traces have the same physical prefix;
||| both exact decompositions are checked, not inferred from a word.
public export
0 root5PrimitivePassage : NativeRootPassage Nat Bool Unit String (\key => Unit) (anchorTrace True) (fst root5Advanced)
root5PrimitivePassage = MkNativeRootPassage 5 (anchorComponent False) (ORetire 3)
  (anchorState 10) (anchorState 11) (anchorState 12) (root5EarlyState False) (root5EarlyState True)
  (fst root5SharedPrefix)
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 3) ORetireTag (aLateRetire3 anchorNative))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (anchorComponent False)) OInsertTag (aLateRoot5 anchorNative))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (anchorComponent False)) OInsertTag (earlyChecked root5TerminalSquare))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 3) ORetireTag (laterChecked root5TerminalSquare))
  NoTransitions NoTransitions
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd (anchorState 12))
  (DGamma.CP5AvailabilityAwarePlacement.AvailabilityEnd (root5EarlyState True)) Refl Refl Refl Refl Refl Refl Refl

||| Whole external orchestration is derived locally: skip the observed
||| ChildOf0 retire on each side, match Root5, then retain earlier Root4
||| at its identical physical position. The common earlier core is owned.
export
0 root5PassageExternal : SameExternalOrchestration (fst fixtureDictionaries) (anchorTrace True) (fst root5Advanced)
root5PassageExternal = prefixOwnedPreservesExternal (fst fixtureDictionaries) 0 (anchorSegment 0)
  [Refl, Refl, Refl, Refl, Refl, Refl]
  (MoreTransitions (passageNewRoot anchorPrimitivePassage)
    (MoreTransitions (passageOldCross root5PrimitivePassage) (MoreTransitions (passageOldRoot root5PrimitivePassage) NoTransitions)))
  (MoreTransitions (passageNewRoot anchorPrimitivePassage)
    (MoreTransitions (passageNewRoot root5PrimitivePassage) (MoreTransitions (passageNewCross root5PrimitivePassage) NoTransitions)))
  (MatchExternalInput (OInsert 4 Root (anchorComponent True))
    (passageNewRoot anchorPrimitivePassage)
    (MoreTransitions (passageOldCross root5PrimitivePassage) (MoreTransitions (passageOldRoot root5PrimitivePassage) NoTransitions))
    (RootInsertStep Refl)
    (passageNewRoot anchorPrimitivePassage)
    (MoreTransitions (passageNewRoot root5PrimitivePassage) (MoreTransitions (passageNewCross root5PrimitivePassage) NoTransitions))
    (RootInsertStep Refl) Refl Refl
    (SkipLeftInternal (passageOldCross root5PrimitivePassage) (MoreTransitions (passageOldRoot root5PrimitivePassage) NoTransitions)
      (\root => absurd (trans (sym (rootInputHasNoPhaseOwner (fst fixtureDictionaries)
        (passageOldCross root5PrimitivePassage) root)) (Refl {x = Just (the Nat 0)})))
      (MatchExternalInput (OInsert 5 Root (anchorComponent False))
        (passageOldRoot root5PrimitivePassage) NoTransitions (RootInsertStep Refl)
        (passageNewRoot root5PrimitivePassage) (MoreTransitions (passageNewCross root5PrimitivePassage) NoTransitions)
        (RootInsertStep Refl) Refl Refl
        (SkipRightInternal (passageNewCross root5PrimitivePassage) NoTransitions
          (\root => absurd (trans (sym (rootInputHasNoPhaseOwner (fst fixtureDictionaries)
            (passageNewCross root5PrimitivePassage) root)) (Refl {x = Just (the Nat 0)})))
          SameExternalOrchestrationEnd))))
