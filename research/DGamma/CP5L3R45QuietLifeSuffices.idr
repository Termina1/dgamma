module DGamma.CP5L3R45QuietLifeSuffices

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R45ClosedLife
import DGamma.CP5L3R45QuietLifeFields
import Data.Maybe

%default total
%unbound_implicits off

||| Mixed closed phases fail the presence comparison. Two clean inactive
||| rows need no comparison of views or undo; for two active rows use the
||| view readbacks and the extensional accumulator relation independently.
public export
0 l3r45QuietLifeSuffices :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} -> {raw : NameBijection name} ->
  {lifeL, lifeR : Lifecycle key value world error name deps provision} ->
  {targetL, targetR : Maybe (View name deps)} ->
  L3R45ClosedLife lifeL targetL -> L3R45ClosedLife lifeR targetR ->
  L3R45QuietLifeFields raw lifeL lifeR targetL targetR -> LifecycleRelatedBy raw lifeL lifeR
l3r45QuietLifeSuffices QuietClean QuietClean _ = RenamedInactive Refl
l3r45QuietLifeSuffices QuietClean (QuietActive _ _) fields = void (uninhabited (targetPresenceAgreement fields))
l3r45QuietLifeSuffices (QuietActive _ _) QuietClean fields = void (uninhabited (sym (targetPresenceAgreement fields)))
l3r45QuietLifeSuffices {error} (QuietActive undoL viewL) (QuietActive undoR viewR) fields = RenamedActive {error}
  (activeAccumulatorAgreement fields undoL undoR viewL viewR Refl Refl)
  (targetProviderAgreement fields viewL viewR Refl Refl)
