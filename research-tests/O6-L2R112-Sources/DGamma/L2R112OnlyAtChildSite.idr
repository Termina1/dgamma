module DGamma.L2R112OnlyAtChildSite

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112ChildSite

%default total
%unbound_implicits off

||| Any successful requested ordinal is exactly five past the supplied
||| actual raw-name insertion, even when it came from the initial scan.
export
0 onlyAtChildSite : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> {0 input : NativeInput initialName initialKey initial} ->
  {0 j, slot : Nat} -> {0 hit : RootBirthAt (tape input) slot} -> {0 five : FiveBeforeBirth hit} ->
  ChildSite (tape input) child j ->
  RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability input) -> slot = j + 5
onlyAtChildSite (AtChildBirth parent payload site exact) success =
  trans (necessaryAtAnyChildBirth success parent payload site) (cong (+ 5) exact)
