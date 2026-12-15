module DGamma.R250GeneratedFromHit

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike

%default total
%unbound_implicits off

||| Repackage an authentic located child action as its generated birth.
||| Its all-action view is exactly the same dependent witness.
public export
0 r250GeneratedFromHit : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {child, parent : name} -> {component : Component key value world error} ->
  (hit : LocatedActionOccurrence (OInsert child (ChildOf parent) component) tape) ->
  (birth : LocatedGeneratedRegistration child parent component tape ** generatedRegistrationActionOccurrence birth = hit)
r250GeneratedFromHit (MkLocatedActionOccurrence before afterState front native tail actionExact whole) =
  (MkLocatedGeneratedRegistration before afterState front native tail actionExact whole ** Refl)
