module DGamma.L2R76RootSnapshotsAtActualStep

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R76RootInsertSnapshot

%default total
%unbound_implicits off

||| This transports a suffix Root along two real checked insertions. The
||| right edge's dictionaries and result remain those of the reached tape.
export
0 rootSnapshotsAtActualStep : (nl : DecEq Nat) -> (kl : DecEq Bool) -> (actor : Nat) ->
  (comp : Component Bool (\_ => Unit) Unit String) -> (a, b, c, d : SystemState Nat Bool (\_ => Unit) Unit String) ->
  (tag : RuleTag) -> (0 old : checkedApplyAction @{nl} @{kl} (OInsert actor Root comp) a = Just (tag, b)) ->
  (right : Transition c d) -> (0 label : transitionAction right = OInsert actor Root comp) ->
  (0 same : runtimeSnapshot a = runtimeSnapshot c) -> runtimeSnapshot b = runtimeSnapshot d
rootSnapshotsAtActualStep nl kl actor comp a b c d tag old (Fired nr kr op rule new) label same =
  trans (rootInsertSnapshot nl kl actor comp a b tag old)
    (trans (cong (\(MkRuntimeSnapshot world rows) => MkRuntimeSnapshot world (Bind actor (freshFiber comp Root) :: rows)) same)
      (sym (rootInsertSnapshot nr kr actor comp c d rule
        (replace {p = \action => checkedApplyAction @{nr} @{kr} action c = Just (rule, d)} label new))))
