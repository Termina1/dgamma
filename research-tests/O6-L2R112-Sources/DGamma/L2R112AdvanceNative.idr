module DGamma.L2R112AdvanceNative

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R111CertifiedPayloadWhole
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput

%default total
%unbound_implicits off

||| Advance to the exact returned native destination, tape, production
||| availability, and transported raw-name uniqueness. No replay.
public export
advanceNative : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> (input : NativeInput initialName initialKey initial) ->
  {0 slot : Nat} -> {0 hit : RootBirthAt (tape input) slot} -> {0 five : FiveBeforeBirth hit} ->
  RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability input) ->
  NativeInput initialName initialKey initial
advanceNative input success = attach (certificate (landed success))
  where
    attach : CertifiedWholeRelocation ne ke initialName initialKey owner child (birthRoot hit) (birthComponent hit)
      (rootOccurrence hit) (observedCut five) (preBirthTrail hit) (availability input) ->
      NativeInput initialName initialKey initial
    attach (ReachedCertifiedWhole run _ _ unique _ _ _ _) =
      MkNativeInput (suffixDestination (continued run)) (wholeTape run) (wholeAvailability run) (initialValid input) unique
