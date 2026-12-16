module DGamma.L2R112ExcludeAtPayloadRefusal

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R111DiscoverRequestedPayload
import DGamma.L2R111RequestedPayloadResult
import DGamma.L2R111RequestedPayloadSuccess
import DGamma.L2R112NativeInput
import DGamma.L2R112RequestPayload
import DGamma.L2R112ChildSite
import DGamma.L2R112OnlyAtChildSite
import DGamma.L2R112IsPayloadRefusal
import DGamma.L2R112NoFurtherPayload

%default total
%unbound_implicits off

||| A success anywhere would have requested the very ordinal with this
||| stored original refusal. Both equations refer to the identical call.
export
0 excludeAtPayloadRefusal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne, initialName : DecEq name} -> {0 ke, initialKey : DecEq key} -> {0 owner, child : name} ->
  {initial : SystemState name key value world error} -> (input : NativeInput initialName initialKey initial) ->
  {j : Nat} -> (0 anchor : ChildSite (tape input) child j) ->
  (answer : RequestedPayloadResult ne ke initialName initialKey owner child (availability input) (j + 5)) ->
  (0 refused : IsPayloadRefusal answer) ->
  (0 atRefusal : requestPayload ne ke owner child input (j + 5) = answer) -> NoFurtherPayload ne ke owner child input
excludeAtPayloadRefusal {ne} {ke} {owner} {child} input {j} anchor answer refused atRefusal =
  \hit, five, success, literal => atSame (onlyAtChildSite {input} anchor success) hit five success literal
  where
    0 atSame : {0 other : Nat} -> (0 same : other = j + 5) ->
      (0 hit : RootBirthAt (tape input) other) -> (0 five : FiveBeforeBirth hit) ->
      (0 success : RequestedPayloadSuccess ne ke initialName initialKey owner child hit five (availability input)) ->
      (0 literal : requestPayload ne ke owner child input other = RequestedReached hit five success) -> Void
    atSame Refl hit five success literal =
      replace {p = \seen => IsPayloadRefusal seen} (trans (sym atRefusal) literal) refused
