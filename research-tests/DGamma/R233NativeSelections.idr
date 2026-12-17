module DGamma.R233NativeSelections

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R221BABlockFields
import DGamma.R231Cut16Body
import DGamma.R231Cut16Sanction
import DGamma.R232RepairedCut
import DGamma.R233PairSelection
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Instantiate the independent two-member selector on the real BA run.
||| The two band reads are indexed by the returned members, not a second
||| pair of witnesses or a reduction through R222's opaque decomposition.
export
0 r233BASelectedRead :
  (chosen : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) [0,4] (licensedTrace (DPair.snd r220BAPlan)) **
    (transitionCount (traceBeforeBlock (decomposedBlock chosen 0 Here)) = 2,
     actorBlockTransitionCount (decomposedBlock chosen 0 Here) = 8,
     transitionCount (traceBeforeBlock (decomposedBlock chosen 4 (There Here))) = 10,
     actorBlockTransitionCount (decomposedBlock chosen 4 (There Here)) = 8))
r233BASelectedRead = observe (licensedTrace (DPair.snd r220BAPlan)) r221BABlock0 r221BABlock4
  (MkBlockBefore NoTransitions Refl) r221BALifecycleCoverage r221BABlockPositions
  where
    0 observe : {first, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (run : Transitions first last) ->
      (early : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
        (the (DecEq ToyKey) %search) 0 run) ->
      (late : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
        (the (DecEq ToyKey) %search) 4 run) ->
      BlockBefore Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
        (the (DecEq ToyKey) %search) run 0 4 early late -> LifecycleActorsCovered [0,4] run ->
      (transitionCount (traceBeforeBlock early) = 2, transitionCount (blockBody early) = 7,
       transitionCount (traceBeforeBlock late) = 10, transitionCount (blockBody late) = 7) ->
      (chosen : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
        (the (DecEq ToyKey) %search) [0,4] run **
        (transitionCount (traceBeforeBlock (decomposedBlock chosen 0 Here)) = 2,
         actorBlockTransitionCount (decomposedBlock chosen 0 Here) = 8,
         transitionCount (traceBeforeBlock (decomposedBlock chosen 4 (There Here))) = 10,
         actorBlockTransitionCount (decomposedBlock chosen 4 (There Here)) = 8))
    observe run early late physical covered (earlyAt, earlySize, lateAt, lateSize) =
      (r233TwoBlockDecomposition run early late (\same => case same of Refl impossible) physical covered **
        (earlyAt, cong S earlySize, lateAt, cong S lateSize))

||| The original owner 0 remains installed through the two checked controls
||| already in the cut-16 block's physical suffix.
export
0 r233Cut16DisposalInstalled : InstalledTrace Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 cut16RightSuffix
r233Cut16DisposalInstalled = InstalledStep (ORetire 2) ORetireTag Refl _ Refl
  (InstalledStep (ORemove 2) ORemoveTag Refl NoTransitions Refl (InstalledEnd Refl))

||| Exercise the generic reselector on the *original* cut-16 decomposition
||| and its exact next controls. Only local checked grammar is supplied;
||| the new selector and native order are the generic constructor's output.
export
0 r233ReselectedFromCut16 :
  (chosen : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
    (the (DecEq ToyKey) %search) [4,0] (licensedTrace r213PairPlan) **
    ordered : BlockBefore Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
      (the (DecEq ToyKey) %search) (licensedTrace r213PairPlan) 4 0
      (decomposedBlock chosen 4 Here) (decomposedBlock chosen 0 (There Here)) **
    (transitionCount (betweenBlocks ordered) = 0,
     blockPreStart (decomposedBlock chosen 0 (There Here)) = r213PairCut 10,
     blockStart (decomposedBlock chosen 0 (There Here)) = r213PairCut 11,
     actorBlockTransitionCount (decomposedBlock chosen 0 (There Here)) = 8))
r233ReselectedFromCut16 = readSelection (licensedTrace r213PairPlan) cut16NominalDecomposition
  cut16RightSuffix NoTransitions Refl r233Cut16DisposalInstalled appendedGrammar
  Refl Refl Refl (cong (+ 2) (Builtin.fst (Builtin.snd cut16RightBoundary)))
  where
    0 appendedGrammar : ActorLifecycleOnly (the (DecEq Nat) %search) 0
      (appendTransitions (blockBody cut16RightBlock) cut16RightSuffix)
    appendedGrammar = ActorWithForcedRoots (licensedTrace r213PairRightCore) (Builtin.fst r213PairRightGrammar)
      (appendTransitions cut16RightFirst cut16RightSuffix)
      (ForcedBundleInsert 2 providerComponent _ _ Refl (KeyReleased cut16RightRelease)
        (ForcedBundleRetire 2 (freshFiber providerComponent Root) _ _ Here Refl Refl Refl
          (ForcedBundleRemove 2 (retireFiber (freshFiber providerComponent Root)) _ _ Here Refl Refl Refl ForcedBundleEnd)))

    0 readSelection : {first, last, newEnd : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (run : Transitions first last) ->
      (old : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
        (the (DecEq ToyKey) %search) [4,0] run) ->
      (added : Transitions (blockEnd (decomposedBlock old 0 (There Here))) newEnd) ->
      (rest : Transitions newEnd last) ->
      appendTransitions added rest = traceAfterBlock (decomposedBlock old 0 (There Here)) ->
      InstalledTrace Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
        (the (DecEq ToyKey) %search) 0 added ->
      ActorLifecycleOnly (the (DecEq Nat) %search) 0 (appendTransitions (blockBody (decomposedBlock old 0 (There Here))) added) ->
      transitionCount (betweenBlocks (decomposedBlocksFollowOrder old 4 0 Here (There Here) (BeforeHere Here))) = 0 ->
      blockPreStart (decomposedBlock old 0 (There Here)) = r213PairCut 10 ->
      blockStart (decomposedBlock old 0 (There Here)) = r213PairCut 11 ->
      actorBlockTransitionCount (decomposedBlock old 0 (There Here)) + transitionCount added = 8 ->
      (chosen : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
        (the (DecEq ToyKey) %search) [4,0] run **
        ordered : BlockBefore Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
          (the (DecEq ToyKey) %search) run 4 0
          (decomposedBlock chosen 4 Here) (decomposedBlock chosen 0 (There Here)) **
        (transitionCount (betweenBlocks ordered) = 0,
         blockPreStart (decomposedBlock chosen 0 (There Here)) = r213PairCut 10,
         blockStart (decomposedBlock chosen 0 (There Here)) = r213PairCut 11,
         actorBlockTransitionCount (decomposedBlock chosen 0 (There Here)) = 8))
    readSelection run old added rest exact installed grammar noGap atPre atStart width =
      case r233ReselectFinalWindow run old (\same => case same of Refl impossible) added rest exact installed grammar of
        (chosen ** order ** (gap, opening, newWidth)) => (chosen ** order **
          (trans gap noGap,
           trans (cong DPair.fst opening) atPre,
           trans (cong (\cuts => DPair.fst (DPair.snd cuts)) opening) atStart,
           trans newWidth width))
