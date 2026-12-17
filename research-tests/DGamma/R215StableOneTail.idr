module DGamma.R215StableOneTail

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5O19AttachedPairsSpike
import DGamma.Unified
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableOperationalSpike
import DGamma.R215StableDual
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableCrossTraceSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R212SharedProvisionTrace
import DGamma.R212SharedProvisionSanction
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213LeftAttachmentPassage
import Data.List
import Data.List.Elem
import Data.Nat
import Data.Fin
import Decidable.Equality

%default total
%unbound_implicits off

||| Genuine left-bearing/right-free body pair. The right child's Retire and
||| Remove are internal at its actual ChildOf lookups. The pre-existing
||| two-edge Remove/Begin passage is local, not an entire swapped block run.
export
0 r215LeftBearingPermit : O19AtMostOneExternalBlock (the (DecEq Nat) %search)
  (blockBody r213LeftOnlyLeftBlock) (blockBody r213LeftOnlyRightBlock)
r215LeftBearingPermit = selectedTapePermit (fst (nativeBlockRootTape r213LeftOnlyLeftBlock)) []
  (snd (nativeBlockRootTape r213LeftOnlyLeftBlock)) (freeTape (o19ExpandedCoreNoRoot (fst r213PairRightGrammar)))
  (Right Refl)

export
0 r215R212LeftBody : Transitions (r212FixtureState 3) (r212FixtureState 4)
r215R212LeftBody = MoreTransitions (r212EdgeAt (FS (FS (FS FZ)))) NoTransitions

||| Opposite orientation on the concrete R212 checked source. This does not
||| manufacture R212's missing whole-trace sanction or a target replay.
export
0 r215RightBearingPermit : O19AtMostOneExternalBlock (the (DecEq Nat) %search)
  r215R212LeftBody (appendTransitions r212RightCore r212ForcedTail)
r215RightBearingPermit = selectedTapePermit []
  (fst (nativeStableRootTape (the (DecEq Nat) %search) (r212FixtureState 5) (appendTransitions r212RightCore r212ForcedTail)))
  (freeTape (o19ExpandedCoreNoRoot {actor = 4} (CoreLifecycleStep (r212EdgeAt (FS (FS (FS FZ)))) NoTransitions Refl Refl CoreLifecycleEnd)))
  (snd (nativeStableRootTape (the (DecEq Nat) %search) (r212FixtureState 5) (appendTransitions r212RightCore r212ForcedTail)))
  (Left Refl)

export
0 r215LeftOnlyLocated : (actor : Nat) -> Elem actor [4,0] ->
  LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) actor (licensedTrace r213LeftOnlyPlan)
r215LeftOnlyLocated _ Here = r213LeftOnlyLeftBlock
r215LeftOnlyLocated _ (There later) = case later of
  Here => r213LeftOnlyRightBlock
  There missing => absurd missing

export
0 r215LeftOnlyFreeRight : nativeBlockMarked [4,0] r215LeftOnlyLocated 0 = False
r215LeftOnlyFreeRight = trans (nativeBlockMarkCorrect [4,0] r215PairActorsUnique r215LeftOnlyLocated 0 (There Here))
  (cong hasExternalWord (sameNativeRootWord
    (sameExternalOrchestrationReflexiveSpike (the (DecEq Nat) %search) (blockBody r213LeftOnlyRightBlock))
    (snd (nativeBlockRootTape r213LeftOnlyRightBlock))
    (freeTape (o19ExpandedCoreNoRoot (fst r213PairRightGrammar)))))

||| The computed path takes this one-tail order inversion. It does NOT rely
||| on the now-forbidden two-bearing reversal of the R214 source.
export
0 r215LeftOnlySelected : StableExchange (nativeBlockMarked [4,0] r215LeftOnlyLocated) [4,0] [0,4]
r215LeftOnlySelected = singleStableExchange
  (bubbleStable (nativeBlockMarked [4,0] r215LeftOnlyLocated) 0 [4,0] (There Here)
    r215PairActorsUnique {laterBearing = []} (Left r215LeftOnlyFreeRight))
  (bubbleSecondFreeIsOne (nativeBlockMarked [4,0] r215LeftOnlyLocated) 4 0 []
    r215PairActorsUnique r215LeftOnlyFreeRight)

export
0 r215LeftOriginalBoundary : Transitions (r213PairCut 9) (r213PairCut 11)
r215LeftOriginalBoundary = MoreTransitions
  (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (ORemove 6) ORemoveTag Refl)
  (MoreTransitions (Fired (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (LBegin 0) LBeginTag Refl) NoTransitions)

||| Native SAME external word on the checked local OA/AO passage: actual
||| Root lookup both before and after the other actor's opening. This is
||| one edge crossing from the selected blocks, not their complete product.
export
0 r215LeftBoundarySameExternal : SameExternalOrchestration (the (DecEq Nat) %search)
  r215LeftOriginalBoundary r213LeftTailControlPassage
r215LeftBoundarySameExternal = SkipRightInternal _ _ (\root => absurd (o19AttachedRootNonLifecycle root))
  (MatchExternalInput (ORemove 6) _ _
    (RootRemoveStep (retireFiber (freshFiber providerComponent Root)) Refl Refl Refl) _ _
    (RootRemoveStep (retireFiber (freshFiber providerComponent Root)) Refl Refl Refl) Refl Refl
    (SkipLeftInternal _ _ (\root => absurd (o19AttachedRootNonLifecycle root)) SameExternalOrchestrationEnd))
