module DGamma.R215StableDual

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.Section3Example
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19RootInputSeparationSpike
import DGamma.Unified
import Data.Maybe
import Data.Nat
import DGamma.CP5O19StableAlignmentSpike
import DGamma.CP5O19StableRootsSpike
import DGamma.CP5O19StableOperationalSpike
import DGamma.CP5O19StableCrossTraceSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Both physically selected tails include real root Insert/Retire/Remove.
||| The controls are not blindly accepted based on ORetire/ORemove tags.
export
0 r215DualNativeWords :
  (fst (nativeBlockRootTape r213PairLeftBlock) = [OInsert 6 Root providerComponent, ORetire 6, ORemove 6],
   fst (nativeBlockRootTape r213PairRightBlock) = [OInsert 2 Root providerComponent, ORetire 2, ORemove 2])
r215DualNativeWords =
  (sameNativeRootWord (sameExternalOrchestrationReflexiveSpike (the (DecEq Nat) %search) (blockBody r213PairLeftBlock))
    (snd (nativeBlockRootTape r213PairLeftBlock))
    (appendRootTape (licensedTrace r213PairLeftTail) (freeTape (o19ExpandedCoreNoRoot (fst r213PairLeftGrammar)))
      (TapeExternal _ _ (RootInsertStep Refl)
        (TapeExternal _ _ (RootRetireStep (freshFiber providerComponent Root) Refl Refl Refl)
          (TapeExternal _ _ (RootRemoveStep (retireFiber (freshFiber providerComponent Root)) Refl Refl Refl) TapeEnd)))),
   sameNativeRootWord (sameExternalOrchestrationReflexiveSpike (the (DecEq Nat) %search) (blockBody r213PairRightBlock))
    (snd (nativeBlockRootTape r213PairRightBlock))
    (appendRootTape (licensedTrace r213PairRightTail) (freeTape (o19ExpandedCoreNoRoot (fst r213PairRightGrammar)))
      (TapeExternal _ _ (RootInsertStep Refl)
        (TapeExternal _ _ (RootRetireStep (freshFiber providerComponent Root) Refl Refl Refl)
          (TapeExternal _ _ (RootRemoveStep (retireFiber (freshFiber providerComponent Root)) Refl Refl Refl) TapeEnd)))))

export
0 r215PairActorsUnique : UniqueActors [the Nat 4,0]
r215PairActorsUnique = DistinctActor (\member => case member of Here impossible; There rest => absurd rest)
  (DistinctActor absurd EmptyActors)

||| The harmful reversal is unreachable by the stable scheduler, including
||| when the pre-existing R214b bundle and applicable safety are available.
export
0 r215NoHarmfulAlignment : Not (StablePath (nativeBlockMarked [4,0] (decomposedBlock r213PairDecomposition)) [4,0] [0,4])
r215NoHarmfulAlignment plan = disjoint (trans (sym original) (trans (pathBearingOrder plan) reversed))
  where
    bearing : Nat -> Bool
    bearing = nativeBlockMarked [4,0] (decomposedBlock r213PairDecomposition)
    0 leftMark : bearing 4 = True
    leftMark = trans (nativeBlockMarkCorrect [4,0] r215PairActorsUnique (decomposedBlock r213PairDecomposition) 4 Here)
      (cong hasExternalWord (fst r215DualNativeWords))
    0 rightMark : bearing 0 = True
    rightMark = trans (nativeBlockMarkCorrect [4,0] r215PairActorsUnique (decomposedBlock r213PairDecomposition) 0 (There Here))
      (cong hasExternalWord (snd r215DualNativeWords))
    0 original : bearingOrder bearing [4,0] = [4,0]
    original = trans (bearingConsMarked bearing 4 [0] leftMark) (cong (4 ::) (bearingConsMarked bearing 0 [] rightMark))
    0 reversed : bearingOrder bearing [0,4] = [0,4]
    reversed = trans (bearingConsMarked bearing 0 [4] rightMark) (cong (0 ::) (bearingConsMarked bearing 4 [] leftMark))
    0 disjoint : Not ([the Nat 4,0] = [0,4])
    disjoint same = case same of Refl impossible
