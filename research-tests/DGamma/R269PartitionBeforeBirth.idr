module DGamma.R269PartitionBeforeBirth

import Control.Relation
import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianLengthSpike
import DGamma.R268NativeCut
import DGamma.R269LocalHit
import DGamma.R269ReleasePartition
import DGamma.R269ReleaseSourceBound

%default total
%unbound_implicits off

||| The partition bounds the exact release before an actual birth at the
||| owner end, in both branches. This does not require the cuts to be adjacent.
public export
0 r269PartitionBeforeBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {at, width, original : Nat} -> {before : R268NativeCut tape at} -> {afterRoot : R268NativeCut tape (S at)} ->
  {ownerRead : R268NativeCut (cutBack afterRoot) width} ->
  {request : Action name key value world error} -> {hit : LocatedActionOccurrence request tape} ->
  R269ReleasePartition before afterRoot ownerRead hit original ->
  {root : name} -> {component : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root component) tape) ->
  locatedActionOrdinal birth = S at + transitionCount (cutFront ownerRead) ->
  LT (locatedActionOrdinal hit) (locatedActionOrdinal birth)
r269PartitionBeforeBirth {at} {ownerRead} (MkR269ReleasePartition (Left (_, crossed, _))) birth boundary =
  transitive crossed (replace {p = LTE at} (sym boundary) (lteSuccLeft (lteAddRight (S at))))
r269PartitionBeforeBirth {at} {afterRoot} {ownerRead} {hit} (MkR269ReleasePartition (Right (_, _, local))) birth boundary =
  replace {p = LT (locatedActionOrdinal hit)}
    (trans (o19TransitionCountAppend (cutFront afterRoot) (cutFront ownerRead))
      (trans (cong (+ transitionCount (cutFront ownerRead)) (cutWidth afterRoot)) (sym boundary)))
    (replace {p = \slot => LT slot (transitionCount (appendTransitions (cutFront afterRoot) (cutFront ownerRead)))}
      (sym (localPosition local)) (r269ReleaseSourceBound (cutFront afterRoot) (cutFront ownerRead) (localHit local)))
