module DGamma.L2R112ReachedChildAt

import Data.DPair
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R108ReachedCore
import DGamma.L2R109ReachedChildSite
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R111CertifiedPayloadWhole
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112AdvanceNative
import DGamma.L2R112ChildSite

%default total
%unbound_implicits off

||| The actual restored Child, immediately after the early Root, is at
||| cut k + 1 in the whole returned tape. The suffix is not scanned.
export
0 reachedChildAt : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> (input : NativeInput initialName initialKey initial) ->
  {0 slot : Nat} -> (hit : RootBirthAt (tape input) slot) -> (five : FiveBeforeBirth hit) ->
  (success : RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability input)) ->
  ChildSite (tape (advanceNative input success)) child (S (predecessorOrdinal five))
reachedChildAt {child} {owner} input hit five
    (ReachedRequestedPayload (ReachedCertifiedPayloadWhole (ReachedCertifiedWhole run _ _ _ _ _ _ _) _ _) _ _ _ _) =
  case reachedChildSite (rootOccurrence hit) (observedCut five) run of
    (site ** atNext) => AtChildBirth (ChildOf owner) (selectedChild (movedCore run)) site
      (trans atNext (trans (sym (plusSuccRightSucc (predecessorOrdinal five) 0))
        (cong S (plusZeroRightNeutral (predecessorOrdinal five)))))
