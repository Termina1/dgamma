module DGamma.L2R18AnchorPassage

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R2SmallStates
import DGamma.L2R5Extensional
import DGamma.L2R6Iteration
import DGamma.L2R10OrdinalData
import DGamma.L2R10PhaseScan
import DGamma.L2R11ClassifierSquare
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R16AnchorStates
import DGamma.L2R16AnchorNative
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorTrail
import DGamma.L2R16ProductionBridge
import DGamma.L2R16AnchorSegments
import DGamma.L2R16AnchorSquare
import DGamma.L2R17ExternalWord
import DGamma.L2R18NativePassage
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Literal physical six-edge prefix, then two adjacent native orders and
||| their checked Root5 continuations. Refl checks the exact indexed splits.
public export
0 anchorPrimitivePassage : NativeRootPassage Nat Bool Unit String (\key => Unit) (anchorTrace False) (anchorTrace True)
anchorPrimitivePassage = MkNativeRootPassage 4 (anchorComponent True) (ORetire 3)
  (anchorState 6) (anchorState 7) (anchorState 8) (anchorState 10) (anchorState 11)
  (trailTrace (anchorSegment 0))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 3) ORetireTag (aRetire3 anchorNative))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag (aRoot4 anchorNative))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 4 Root (anchorComponent True)) OInsertTag (aEarlyRoot4 anchorNative))
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 3) ORetireTag (aLateRetire3 anchorNative))
  (trailTrace (anchorSegment 1)) (trailTrace (anchorSegment 2))
  (anchorSegment 1) (anchorSegment 2) Refl Refl Refl Refl Refl Refl Refl
  where
    0 trailTrace : {first, finalState : SystemState Nat Bool (\key => Unit) Unit String} ->
      {0 trace : Transitions first finalState} ->
      DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\key => Unit) trace ->
      Transitions first finalState
    trailTrace {trace} trail = trace

||| Exact production relation for the two native words. The actual ChildOf0
||| Retire3 is not a root control at EITHER source, and Root5 is matched on
||| the real continuation edges. No global orchestration premise is used.
export
0 anchorPassageExternal : SameExternalOrchestration (fst fixtureDictionaries) (anchorTrace False) (anchorTrace True)
anchorPassageExternal = nativePassageExternal (fst fixtureDictionaries) 0 anchorPrimitivePassage
  (anchorSegment 0) [Refl, Refl, Refl, Refl, Refl, Refl] Refl Refl
  (MatchExternalInput (OInsert 5 Root (anchorComponent False))
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (anchorComponent False)) OInsertTag (aRoot5 anchorNative))
    NoTransitions (RootInsertStep Refl)
    (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 5 Root (anchorComponent False)) OInsertTag (aLateRoot5 anchorNative))
    NoTransitions (RootInsertStep Refl) Refl Refl SameExternalOrchestrationEnd)

||| The root5 continuation really extends the local square to both native
||| final states, using the checked suffix frame, not assuming its endpoint.
export
0 anchorPassageEndpoint : RegistryExtensional Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (anchorState 9) (anchorState 12)
anchorPassageEndpoint = nativeSuffixEndpoints (fst fixtureDictionaries) (snd fixtureDictionaries)
  anchorSuffixFrames (squareEndpoint anchorSquare)

||| The complete checked words, not just the two local pair actions, and
||| their fixed external root birth order. M6 also proves the full relation.
export
0 anchorPassageWords :
  (nativeActionWord (researchAvailability (anchorTrail False)),
   nativeActionWord (researchAvailability (anchorTrail True)),
   rootBirthWord (anchorTrace False), rootBirthWord (anchorTrace True)) =
  ([LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2, ORemove 2,
    ORetire 3, OInsert 4 Root (anchorComponent True), OInsert 5 Root (anchorComponent False)],
   [LBegin 0, LAdvance 0, ORetire 1, ORemove 1, ORetire 2, ORemove 2,
    OInsert 4 Root (anchorComponent True), ORetire 3, OInsert 5 Root (anchorComponent False)],
   [4, 5], [4, 5])
anchorPassageWords = Refl
