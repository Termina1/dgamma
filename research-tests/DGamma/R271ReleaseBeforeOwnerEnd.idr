module DGamma.R271ReleaseBeforeOwnerEnd

import Control.Relation
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R236NativeTape
import DGamma.R268NativeCut
import DGamma.R269LocalHit
import DGamma.R269ReleasePartition
import DGamma.R269ReleaseSourceBound

%default total
%unbound_implicits off

||| Both partition branches place the mapped Remove before the native
||| owner-end coordinate. No assumption that the compared birth is first.
public export
0 r271ReleaseBeforeOwnerEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {at, width, original : Nat} -> {before : R268NativeCut tape at} -> {afterRoot : R268NativeCut tape (S at)} ->
  {ownerRead : R268NativeCut (cutBack afterRoot) width} ->
  {request : Action name key value world error} -> {hit : LocatedActionOccurrence request tape} ->
  R269ReleasePartition before afterRoot ownerRead hit original ->
  LT (locatedActionOrdinal hit) (S at + transitionCount (cutFront ownerRead))
r271ReleaseBeforeOwnerEnd {at} (MkR269ReleasePartition (Left (_, crossed, _))) =
  transitive crossed (lteSuccLeft (lteAddRight (S at)))
r271ReleaseBeforeOwnerEnd {afterRoot} {ownerRead} {hit} (MkR269ReleasePartition (Right (_, _, local))) =
  replace {p = LT (locatedActionOrdinal hit)}
    (trans (r236NativeAppendCount (cutFront afterRoot) (cutFront ownerRead))
      (cong (+ transitionCount (cutFront ownerRead)) (cutWidth afterRoot)))
    (replace {p = \slot => LT slot (transitionCount (appendTransitions (cutFront afterRoot) (cutFront ownerRead)))}
      (sym (localPosition local)) (r269ReleaseSourceBound (cutFront afterRoot) (cutFront ownerRead) (localHit local)))
