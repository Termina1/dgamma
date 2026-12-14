module DGamma.CP5L3R9ScanRetirementOrdinal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R9DecideRetireAction
import DGamma.CP5L3R9FirstRetirement
import DGamma.CP5L3R9FirstRetirementTail
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Structural native ordinal scan (erased certificate). An empty answer
||| excludes every eligible readback; a positive answer gives the least.
export
0 l3r9ScanRetirementOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} -> (nameEq : DecEq name) ->
  {initial, finalState : SystemState name key value world error} ->
  (selected : name) -> (cut : Nat) -> (tape : Transitions initial finalState) ->
  Either ((other : Nat) -> LTE cut other ->
    rawClosingActionAt name key world error value other tape = Just (ORetire selected) -> Void)
    (L3R9FirstRetirement selected cut tape)
l3r9ScanRetirementOrdinal nameEq selected cut NoTransitions =
  Left (\other, allowed, observed => case observed of Refl impossible)
l3r9ScanRetirementOrdinal nameEq selected (S cut) (MoreTransitions step rest) =
  l3r9FirstRetirementTail step rest selected (S cut) cut
    (\allowed, observed => case allowed of LTESucc _ impossible)
    (\other, allowed => case allowed of LTESucc smaller => smaller) (\other, allowed => LTESucc allowed)
    (l3r9ScanRetirementOrdinal nameEq selected cut rest)
l3r9ScanRetirementOrdinal nameEq selected Z (MoreTransitions (Fired stepNameEq stepKeyEq action tag checked) rest) =
  case l3r9DecideRetireAction nameEq selected action of
    Yes exact => Right (MkL3R9FirstRetirement Z LTEZero (cong Just exact)
      (\other, allowed, observed => LTEZero))
    No different => l3r9FirstRetirementTail (Fired stepNameEq stepKeyEq action tag checked) rest selected Z Z
      (\allowed, observed => different (justInjective observed))
      (\other, allowed => LTEZero) (\other, allowed => LTEZero)
      (l3r9ScanRetirementOrdinal nameEq selected Z rest)
