module DGamma.L2R69RootlessCuts

import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32RouteBirths
import DGamma.L2R66RootBirthNames
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift grammar exclusion on a rootless checked segment to exact cut
||| facts. The list is used only for emptiness, never to identify a row.
export
0 rootlessCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {initial, current, final : SystemState name key value world error} ->
  (past : Transitions initial current) -> (tail : Transitions current final) ->
  (0 empty : rootBirthNames tail = []) -> NativeCutFacts (RootBirthAtCut ne ke) past tail
rootlessCuts ne ke past NoTransitions empty = NativeCutEnd
rootlessCuts ne ke past (MoreTransitions (Fired _ _ (OInsert _ Root _) _ _) _) empty = case empty of Refl impossible
rootlessCuts ne ke past (MoreTransitions edge@(Fired _ _ (OInsert _ (ChildOf _) _) _ _) rest) empty =
  NativeCutStep (\_, _, exact => case exact of Refl impossible)
    (rootlessCuts ne ke (appendTransitions past (MoreTransitions edge NoTransitions)) rest empty)
rootlessCuts ne ke past (MoreTransitions edge@(Fired _ _ (ORetire _) _ _) rest) empty =
  NativeCutStep (\_, _, exact => case exact of Refl impossible)
    (rootlessCuts ne ke (appendTransitions past (MoreTransitions edge NoTransitions)) rest empty)
rootlessCuts ne ke past (MoreTransitions edge@(Fired _ _ (ORemove _) _ _) rest) empty =
  NativeCutStep (\_, _, exact => case exact of Refl impossible)
    (rootlessCuts ne ke (appendTransitions past (MoreTransitions edge NoTransitions)) rest empty)
rootlessCuts ne ke past (MoreTransitions edge@(Fired _ _ (LBegin _) _ _) rest) empty =
  NativeCutStep (\_, _, exact => case exact of Refl impossible)
    (rootlessCuts ne ke (appendTransitions past (MoreTransitions edge NoTransitions)) rest empty)
rootlessCuts ne ke past (MoreTransitions edge@(Fired _ _ (LAdvance _) _ _) rest) empty =
  NativeCutStep (\_, _, exact => case exact of Refl impossible)
    (rootlessCuts ne ke (appendTransitions past (MoreTransitions edge NoTransitions)) rest empty)
rootlessCuts ne ke past (MoreTransitions edge@(Fired _ _ (LDivert _) _ _) rest) empty =
  NativeCutStep (\_, _, exact => case exact of Refl impossible)
    (rootlessCuts ne ke (appendTransitions past (MoreTransitions edge NoTransitions)) rest empty)
rootlessCuts ne ke past (MoreTransitions edge@(Fired _ _ (LLeave _) _ _) rest) empty =
  NativeCutStep (\_, _, exact => case exact of Refl impossible)
    (rootlessCuts ne ke (appendTransitions past (MoreTransitions edge NoTransitions)) rest empty)
rootlessCuts ne ke past (MoreTransitions edge@(Fired _ _ (LUnload _) _ _) rest) empty =
  NativeCutStep (\_, _, exact => case exact of Refl impossible)
    (rootlessCuts ne ke (appendTransitions past (MoreTransitions edge NoTransitions)) rest empty)
