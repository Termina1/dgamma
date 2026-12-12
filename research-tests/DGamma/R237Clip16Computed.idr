module DGamma.R237Clip16Computed

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R220BATrajectory
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R222MacroOccurrence
import DGamma.R222SerialCheckedReplay
import DGamma.R231Cut16Sanction
import DGamma.R232ForcedTailExtension
import DGamma.R233PairSelection
import DGamma.R233WindowGeometry
import DGamma.R234OriginalDisposal
import DGamma.R236Clip16Safety
import DGamma.R236PickedMacroGeometry
import DGamma.R237SegmentedReplay
import DGamma.R237SegmentedSuccess
import DGamma.R237PickedReplayWords
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Three licenses read from the actual R221 BA windows of the licensed
||| trajectory. No local reference trace is an input to r237ReplaySelected.
export
0 r237ReferenceLocalAlignments :
  (AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (r237CompleteBlock r221BABlock0),
   AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (r237CompleteBlock r221BABlock4),
   AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (traceAfterBlock r221BABlock4))
r237ReferenceLocalAlignments =
  (Builtin.fst (r237AlignedWindowAndSuffix r221BABlock0 (licensedAlignment (DPair.snd r220BAPlan))),
   r237AlignedWindowAndSuffix r221BABlock4 (licensedAlignment (DPair.snd r220BAPlan)))
