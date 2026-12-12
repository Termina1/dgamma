module DGamma.R238PickedWholeWord

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19SurfaceSpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R213ProvisionSource
import DGamma.R214bPairClosed
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R222SerialReplayR214
import DGamma.R222SerialCheckedReplay
import DGamma.R222MacroOccurrence
import DGamma.R223ReturnedReplay
import DGamma.R231Cut16Sanction
import DGamma.R233RepairedLayout
import DGamma.R234OriginalDisposal
import DGamma.R236PickedMacroGeometry
import DGamma.R236Clip16Safety
import DGamma.R236ReselectedSafety
import DGamma.R237PickedReplayWords
import DGamma.R237SegmentedReplay
import DGamma.R238ReturnedCapital
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Whole-word requests from the promoted source members, including
||| the replayed shared prefix and both complete Begin-through-tail blocks.
||| The candidate name map is the specific R220 swap, not inferred by replay.
public export
0 r238PickedWholeWord : R236Clip16Pick -> List (Action Nat ToyKey ToyValue ToyRuntime String)
r238PickedWholeWord picked =
  macroNativeWord (traceBeforeBlock (decomposedBlock (reselected picked) 4 Here)) ++
  map (macroRenameAction (renameForward r220NameSwap))
    (macroNativeWord (r237CompleteBlock (decomposedBlock (reselected picked) 0 (There Here)))) ++
  map (macroRenameAction (renameForward r220NameSwap))
    (macroNativeWord (r237CompleteBlock (decomposedBlock (reselected picked) 4 Here))) ++
  macroNativeWord (traceAfterBlock (decomposedBlock (reselected picked) 0 (There Here)))
