module DGamma.L2R112IteratePayload

import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Calculus
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103IsRootInsert
import DGamma.L2R103NativeEdgeAt
import DGamma.L2R103RootBirthAt
import DGamma.L2R105RootSlotInside
import DGamma.L2R108ChosenSpineRefusal
import DGamma.L2R108OldSlots
import DGamma.L2R108ReachedCore
import DGamma.L2R109OriginalSuffixRefusal
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R110OriginalScannerRefusal
import DGamma.L2R111CertifiedPayloadWhole
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111PayloadWholeRefusal
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112AdvanceChildSite
import DGamma.L2R112AdvanceMeasure
import DGamma.L2R112AdvanceNative
import DGamma.L2R112ChildSite
import DGamma.L2R112IsPayloadRefusal
import DGamma.L2R112NativeInput
import DGamma.L2R112PayloadRun
import DGamma.L2R112RequestPayload
import DGamma.L2R72PhysicalCut
import DGamma.L2R93PacketSlot
import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Try the literal request once, even when the measure is zero. Only
||| an observed success recurses, on the returned native availability
||| and the transferred Child site. The bound is the exact current measure.
export
iteratePayload : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) -> (budget : Nat) ->
  {0 initialName : DecEq name} -> {0 initialKey : DecEq key} -> {initial : SystemState name key value world error} ->
  (input : NativeInput initialName initialKey initial) -> (j : Nat) -> (0 anchor : ChildSite (tape input) child j) ->
  (0 measure : (transitionCount (tape input) `minus` (j + 5)) = budget) ->
  (terminal : NativeInput initialName initialKey initial ** (endChild : Nat ** (steps : Nat **
    Subset (PayloadRun ne ke owner child input j terminal endChild steps) (\_ => LTE steps budget))))
iteratePayload ne ke owner child budget input j anchor measure =
  observe budget measure (requestPayload ne ke owner child input (j + 5)) Refl
  where
    0 Outcome : Nat -> Type
    Outcome remaining = (terminal : NativeInput initialName initialKey initial ** (endChild : Nat ** (steps : Nat **
      Subset (PayloadRun ne ke owner child input j terminal endChild steps) (\_ => LTE steps remaining))))

    finish : (remaining : Nat) ->
      (answer : RequestedPayloadResult ne ke initialName initialKey owner child (availability input) (j + 5)) ->
      (0 rejected : IsPayloadRefusal answer) ->
      (0 literal : requestPayload ne ke owner child input (j + 5) = answer) -> Outcome remaining
    finish remaining answer rejected literal =
      (input ** (j ** (0 ** Element (PayloadStopped anchor answer rejected literal) LTEZero)))

    observe : (remaining : Nat) -> (0 exact : (transitionCount (tape input) `minus` (j + 5)) = remaining) ->
      (answer : RequestedPayloadResult ne ke initialName initialKey owner child (availability input) (j + 5)) ->
      (0 literal : requestPayload ne ke owner child input (j + 5) = answer) -> Outcome remaining
    observe remaining _ (RequestedOutside beyond) literal = finish remaining (RequestedOutside beyond) () literal
    observe remaining _ (RequestedNotRoot seen no) literal = finish remaining (RequestedNotRoot seen no) () literal
    observe remaining _ (RequestedShort hit short) literal = finish remaining (RequestedShort hit short) () literal
    observe remaining _ (RequestedRefused hit five refused) literal = finish remaining (RequestedRefused hit five refused) () literal
    observe Z exact (RequestedReached hit _ _) _ =
      void (absurd (replace {p = LTE 1} exact (minusPos (rootSlotInside hit))))
    observe (S remaining) exact (RequestedReached hit five success) literal =
      case iteratePayload ne ke owner child remaining (advanceNative input success) (S j) (advanceChildSite input hit five success)
        (trans (advanceMeasure input hit five success) (trans (cong (\m => m `minus` 1) exact) (minusSuccOne remaining))) of
          (terminal ** (endChild ** (steps ** Element later within))) =>
            (terminal ** (endChild ** (S steps ** Element (PayloadAdvanced anchor hit five success literal later) (LTESucc within))))
