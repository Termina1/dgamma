module DGamma.R236PickedBirthSupport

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
import DGamma.R213TwoProvisionSanction
import DGamma.R220BATrajectory
import DGamma.R222MacroOccurrence
import DGamma.R231Cut16Body
import DGamma.R231Cut16Sanction
import DGamma.R232ForcedTailExtension
import DGamma.R233PairSelection
import DGamma.R233TypedBody
import DGamma.R234OriginalDisposal
import DGamma.R236NativeTape
import DGamma.R236ReselectionGeometry
import DGamma.R236ReselectedSafety
import DGamma.R236PickedMacroGeometry
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Transport an actual action occurrence along equality of its two
||| indexed native tapes, not along equality of labels or lengths.
export
0 r236OccurrenceOnPhysicalSlice :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {x, y : (start : SystemState name key value world error ** finish : SystemState name key value world error ** Transitions start finish)} ->
  {label : Action name key value world error} -> x = y ->
  LocatedActionOccurrence label (DPair.snd (DPair.snd y)) -> LocatedActionOccurrence label (DPair.snd (DPair.snd x))
r236OccurrenceOnPhysicalSlice Refl hit = hit
