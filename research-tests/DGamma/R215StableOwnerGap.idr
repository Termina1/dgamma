module DGamma.R215StableOwnerGap

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.Unified
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableCrossTraceSpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R214PairRuntime
import DGamma.R215StableDual
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Same real checked global trace and same owner/opening. The frozen located
||| block contract also admits the right core with its real three-root-input
||| suffix *outside* the block. This does not claim normalization completeness.
export
0 r215TrimmedRight : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 (licensedTrace r213PairPlan)
r215TrimmedRight = MkLocatedOpenEpisodeBlock (r213PairCut 10) (r213PairCut 11) (r213PairCut 15)
  (traceBeforeBlock r213PairRightBlock) (blockOpening r213PairRightBlock) (licensedTrace r213PairRightCore)
  (InstalledStep (OInsert 1 (ChildOf 0) providerComponent) OInsertTag Refl _ Refl
    (InstalledStep (ORetire 1) ORetireTag Refl _ Refl
      (InstalledStep (LAdvance 0) LFinishTag Refl _ Refl
        (InstalledStep (ORemove 1) ORemoveTag Refl _ Refl (InstalledEnd Refl)))))
  (ActorWithoutForcedRoots (licensedTrace r213PairRightCore) (fst r213PairRightGrammar))
  (licensedTrace r213PairRightTail) (noEarlierLifecycle r213PairRightBlock)
  (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
    (NoLifecycleByStep _ _ (\life => case life of Refl impossible)
      (NoLifecycleByStep _ _ (\life => case life of Refl impossible) NoLifecycleByEnd)))
  (blockActiveAtFinal r213PairRightBlock) Refl

||| Real limited negative: root-word identity alone cannot determine whether
||| this very owner includes its tail. It does NOT refute the left-marked
||| target ORDER constraint: these two block views do not reverse any actors.
export
0 r215ExactOwnerCoverageGap : Not
  (fst (nativeBlockRootTape r213PairRightBlock) = fst (nativeBlockRootTape r215TrimmedRight))
r215ExactOwnerCoverageGap same = nonEmptyEmpty (trans (sym (snd r215DualNativeWords)) (trans same
  (sameNativeRootWord
    (sameExternalOrchestrationReflexiveSpike (the (DecEq Nat) %search) (blockBody r215TrimmedRight))
    (snd (nativeBlockRootTape r215TrimmedRight)) (freeTape (o19ExpandedCoreNoRoot (fst r213PairRightGrammar))))))
  where
    0 nonEmptyEmpty : Not ([OInsert (the Nat 2) Root providerComponent, ORetire 2, ORemove 2] = [])
    nonEmptyEmpty mismatch = case mismatch of Refl impossible
