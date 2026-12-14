module DGamma.CP5L3R9ProvenanceBeforeRecovery

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R9RecoveryOrdinal
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Data.Nat

%default total
%unbound_implicits off

||| Native retirement provenance gives a strictly earlier actual retirement
||| if a recovery site is observed in the birth's own suffix.
export
0 l3r9ProvenanceBeforeRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, finalState : SystemState name key value world error} ->
  {parent, child : name} -> {suffix : Transitions first finalState} ->
  {recovery : Nat} ->
  (0 provenance : ChildRetirementProvenance parent child suffix) ->
  (0 recovers : L3R9RecoveryOrdinal parent recovery suffix) ->
  (ordinal : Nat ** (LT ordinal recovery,
    rawClosingActionAt name key world error value ordinal suffix = Just (ORetire child)))
l3r9ProvenanceBeforeRecovery (ParentDoesNotRecover absent) observed =
  void (inconsistent absent observed)
  where
    0 inconsistent : {a, b : SystemState name key value world error} ->
      {tape : Transitions a b} -> {site : Nat} ->
      NoParentRecovery parent tape -> L3R9RecoveryOrdinal parent site tape -> Void
    inconsistent (NoParentRecoveryStep _ _ notHere _) (L3R9RecoveryHere _ _ here) = notHere here
    inconsistent (NoParentRecoveryStep _ _ _ later) (L3R9RecoveryLater _ _ observedLater) = inconsistent later observedLater
l3r9ProvenanceBeforeRecovery (ChildRetiredBeforeParent (ChildRetiresLater _ _ notHere _)) (L3R9RecoveryHere _ _ here) =
  void (notHere here)
l3r9ProvenanceBeforeRecovery (ChildRetiredBeforeParent (ChildRetiresLater _ _ _ retires)) (L3R9RecoveryLater _ _ later) =
  case l3r9ProvenanceBeforeRecovery (ChildRetiredBeforeParent retires) later of
    (ordinal ** (earlier, readback)) => (S ordinal ** (LTESucc earlier, readback))
l3r9ProvenanceBeforeRecovery (ChildRetiredBeforeParent (ChildRetiresNow _ _ shape)) (L3R9RecoveryHere _ _ (ParentLeaves acts)) =
  case trans (sym shape) acts of Refl impossible
l3r9ProvenanceBeforeRecovery (ChildRetiredBeforeParent (ChildRetiresNow _ _ shape)) (L3R9RecoveryHere _ _ (ParentDivertsBefore acts)) =
  case trans (sym shape) acts of Refl impossible
l3r9ProvenanceBeforeRecovery (ChildRetiredBeforeParent (ChildRetiresNow _ _ shape)) (L3R9RecoveryHere _ _ (ParentDivertsAfter acts _)) =
  case trans (sym shape) acts of Refl impossible
l3r9ProvenanceBeforeRecovery (ChildRetiredBeforeParent (ChildRetiresNow _ _ shape)) (L3R9RecoveryHere _ _ (ParentRaises acts _)) =
  case trans (sym shape) acts of Refl impossible
l3r9ProvenanceBeforeRecovery (ChildRetiredBeforeParent (ChildRetiresNow (Fired _ _ _ _ _) _ shape)) (L3R9RecoveryLater _ _ _) =
  (Z ** (LTESucc LTEZero, cong Just shape))
