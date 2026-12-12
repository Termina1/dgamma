module DGamma.R237PickedReplayWords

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
import DGamma.R214bPairClosed
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R222MacroOccurrence
import DGamma.R222SerialCheckedReplay
import DGamma.R231Cut16Body
import DGamma.R231Cut16Sanction
import DGamma.R232ForcedTailExtension
import DGamma.R234OriginalDisposal
import DGamma.R236NativeTape
import DGamma.R236ReselectionGeometry
import DGamma.R236ReselectedSafety
import DGamma.R236PickedMacroGeometry
import DGamma.R237SegmentedReplay
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| For one actor, a literal dependent body equality suffices for equality
||| of complete words. This does not identify any Begin or grammar proofs.
export
0 r237CompleteBlockWordCong : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  (one, other : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  (the (start : SystemState name key value world error ** end : SystemState name key value world error ** Transitions start end)
    (blockStart one ** blockEnd one ** blockBody one) = (blockStart other ** blockEnd other ** blockBody other)) ->
  macroNativeWord (r237CompleteBlock one) = macroNativeWord (r237CompleteBlock other)
r237CompleteBlockWordCong {owner} one other sameBody =
  cong (LBegin owner ::) (cong (\slice => macroNativeWord (DPair.snd (DPair.snd slice))) sameBody)
