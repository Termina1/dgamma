module DGamma.R238ReturnedCapital

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213ProvisionSource
import DGamma.R220BATrajectory
import DGamma.R221BAInvariantFinal
import DGamma.R221BABlockShape
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R221BABlockFields
import DGamma.R222SerialCheckedReplay
import DGamma.R222MacroOccurrence
import DGamma.R222SerialReplayR214
import DGamma.R223ReturnedReplay
import DGamma.R238WholeIdentity
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The reference BA and the actual R223 interpreter result share the
||| whole dependent native tape, not just the end or the tagged word.
public export
0 r238R214WholeTapeIdentity :
  the (end : SystemState Nat ToyKey ToyValue ToyRuntime String ** Transitions (r213PairCut 0) end)
    (DPair.fst r220BAPlan ** licensedTrace (DPair.snd r220BAPlan)) =
    (alignedReplayEnd (returnedReplay r223R214DisciplinedReplay) **
     alignedReplayTrace (returnedReplay r223R214DisciplinedReplay))
r238R214WholeTapeIdentity =
  r238WholeReplayIdentity (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (licensedAlignment (DPair.snd r220BAPlan)) (returnedReplay r223R214DisciplinedReplay)
    r222R214ReplayedWord

||| All R221 invariant fields now apply to the native tape the whole-word
||| evaluator actually returned. Transport uses its dependent tape identity.
public export
0 r238R214ReturnedInvariant : ReplayInvariantBundle Nat ToyKey ToyRuntime String ToyValue
  r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  (alignedReplayTrace (returnedReplay r223R214DisciplinedReplay))
r238R214ReturnedInvariant = replace
  {p = \target => ReplayInvariantBundle Nat ToyKey ToyRuntime String ToyValue
    r174ProvisionProtocol (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (DPair.snd target)}
  r238R214WholeTapeIdentity r221BAReplayInvariantBundle

||| The complete nominal decomposition, including native order, disjoint
||| ranges and coverage, holds on the actual R223 returned tape.
public export
0 r238R214ReturnedWindows : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) [0,4]
  (alignedReplayTrace (returnedReplay r223R214DisciplinedReplay))
r238R214ReturnedWindows = replace
  {p = \target => ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) [0,4] (DPair.snd target)}
  r238R214WholeTapeIdentity
  (MkActorBlockDecomposition r221BABlockFor r221BABlocksOrdered r221BABlockRangesDisjoint r221BALifecycleCoverage)
