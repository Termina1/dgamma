module DGamma.L2R76ActualSuffixStep

import Data.DPair
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R13NativeSuffixFrames
import DGamma.L2R75NativeRequests
import DGamma.L2R76SnapshotSuffixAction
import DGamma.L2R76RetireSnapshotsAtActualStep
import DGamma.L2R76RootSnapshotsAtActualStep

%default total
%unbound_implicits off

||| A shared suffix label licenses the appropriate checked-effect lemma.
||| Both transitions are inspected at their actual indexed states.
export
0 actualSuffixStep : {a, b, c, d : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (old : Transition a b) -> (mixed : Transition c d) ->
  (0 allowed : SnapshotSuffixAction (transitionAction old)) ->
  (0 label : transitionAction old = transitionAction mixed) ->
  (0 same : runtimeSnapshot a = runtimeSnapshot c) -> runtimeSnapshot b = runtimeSnapshot d
actualSuffixStep {a} {b} {c} {d} (Fired ne ke (OInsert actor Root comp) tag checked) mixed SnapshotRoot label same =
  rootSnapshotsAtActualStep ne ke actor comp a b c d tag checked mixed (sym label) same
actualSuffixStep {a} {b} {c} {d} (Fired ne ke (ORetire actor) tag checked) mixed SnapshotRetire label same =
  retireSnapshotsAtActualStep ne ke actor a b c d tag checked mixed (sym label) same
