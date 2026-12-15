module DGamma.L2R76RetireSnapshotsAtActualStep

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R76SuffixRetireSnapshots

%default total
%unbound_implicits off

||| This transports a Retire using both actual native evaluator equations.
||| The right transition is inspected, not rebuilt with borrowed dictionaries.
export
0 retireSnapshotsAtActualStep : (nl : DecEq Nat) -> (kl : DecEq Bool) -> (actor : Nat) ->
  (a, b, c, d : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (tag : RuleTag) -> (0 old : checkedApplyAction @{nl} @{kl} (ORetire actor) a = Just (tag, b)) ->
  (right : Transition c d) -> (0 label : transitionAction right = ORetire actor) ->
  (0 same : runtimeSnapshot a = runtimeSnapshot c) -> runtimeSnapshot b = runtimeSnapshot d
retireSnapshotsAtActualStep nl kl actor a b c d tag old (Fired nr kr op rule new) label same =
  suffixRetireSnapshots nl nr kl kr actor a b c d tag rule old
    (replace {p = \action => checkedApplyAction @{nr} @{kr} action c = Just (rule, d)} label new) same
