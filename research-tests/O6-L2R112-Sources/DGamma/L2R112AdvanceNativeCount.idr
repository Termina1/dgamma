module DGamma.L2R112AdvanceNativeCount

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R109WholeLength
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R111CertifiedPayloadWhole
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112AdvanceNative

%default total
%unbound_implicits off

||| Native transition count, not the length of a filtered scanner word.
export
0 advanceNativeCount : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> (input : NativeInput initialName initialKey initial) ->
  {0 slot : Nat} -> (hit : RootBirthAt (tape input) slot) -> (five : FiveBeforeBirth hit) ->
  (success : RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability input)) ->
  transitionCount (tape input) = transitionCount (tape (advanceNative input success))
advanceNativeCount input hit five
    (ReachedRequestedPayload (ReachedCertifiedPayloadWhole (ReachedCertifiedWhole run _ _ _ _ _ _ _) _ _) _ _ _ _) =
  wholeLength (rootOccurrence hit) (observedCut five) run
