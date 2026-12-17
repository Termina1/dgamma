module DGamma.R269PartitionRelease

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268NativeCut
import DGamma.R269ReadLocalHit
import DGamma.R269ReleasePartition

%default total
%unbound_implicits off

||| Clip the exact returned release to the identified native segment.
||| No replacement Remove at a matching label is searched for.
public export
0 r269PartitionRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {at, width : Nat} -> {request : Action name key value world error} ->
  (before : R268NativeCut tape at) -> (afterRoot : R268NativeCut tape (S at)) ->
  (ownerRead : R268NativeCut (cutBack afterRoot) width) -> (hit : LocatedActionOccurrence request tape) ->
  {original : Nat} -> LT (locatedActionOrdinal hit) (S at + transitionCount (cutFront ownerRead)) ->
  Either (S (locatedActionOrdinal hit) = original, LT (locatedActionOrdinal hit) at)
    (locatedActionOrdinal hit = original, LT at (locatedActionOrdinal hit)) ->
  R269ReleasePartition before afterRoot ownerRead hit original
r269PartitionRelease {at} before afterRoot ownerRead hit under (Left (atSource, crossed)) =
  MkR269ReleasePartition (Left (atSource, crossed,
    r269ReadLocalHit NoTransitions (cutFront before) (cutBack before) (cutExact before) hit LTEZero
      (replace {p = LT (locatedActionOrdinal hit)} (sym (cutWidth before)) crossed)))
r269PartitionRelease {at} before afterRoot ownerRead hit under (Right (atSource, remaining)) =
  MkR269ReleasePartition (Right (atSource, remaining,
    r269ReadLocalHit (cutFront afterRoot) (cutFront ownerRead) (cutBack ownerRead)
      (trans (cong (appendTransitions (cutFront afterRoot)) (cutExact ownerRead)) (cutExact afterRoot)) hit
      (replace {p = \slot => LTE slot (locatedActionOrdinal hit)} (sym (cutWidth afterRoot)) remaining)
      (replace {p = \slot => LT (locatedActionOrdinal hit) (slot + transitionCount (cutFront ownerRead))}
        (sym (cutWidth afterRoot)) under)))
