module DGamma.L2R112ChildRequestGeometry

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109WholeRelocation
import DGamma.L2R110CertifiedWholeRelocation
import DGamma.L2R111CertifiedPayloadWhole
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112AdvanceNative
import DGamma.L2R112ChildSite
import DGamma.L2R112OnlyAtChildSite
import DGamma.L2R112OnlyNextRequest

%default total
%unbound_implicits off

||| Necessity at j + 5 and then j + 6, if both requests succeed. The
||| second success is on the first result's own native tape and trail.
export
0 childRequestGeometry : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> (input : NativeInput initialName initialKey initial) ->
  {j, slot, next : Nat} -> (0 anchor : ChildSite (tape input) child j) ->
  (hit : RootBirthAt (tape input) slot) -> (five : FiveBeforeBirth hit) ->
  (first : RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability input)) ->
  {0 later : RootBirthAt (tape (advanceNative input first)) next} -> {0 laterFive : FiveBeforeBirth later} ->
  RequestedPayloadSuccess ne ke initialName initialKey owner child later laterFive (availability (advanceNative input first)) ->
  (slot = j + 5, next = j + 6)
childRequestGeometry input {j} anchor hit five first second =
  (onlyAtChildSite {input} anchor first,
    trans (onlyNextRequest input hit five first second)
      (trans (cong S (onlyAtChildSite {input} anchor first)) (plusSuccRightSucc j 5)))
