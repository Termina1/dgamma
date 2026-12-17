module DGamma.R247PaperActivationLifecycle

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike

%default total
%unbound_implicits off

||| Native Begin, Iter and Finish are lifecycle cells, independently of
||| which one the guarded R245 terminal is.
public export
0 r247PaperActivationLifecycle :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  {edge : Transition before afterState} ->
  PaperActivationStep edge -> isLifecycleAction (transitionAction edge) = True
r247PaperActivationLifecycle (PaperBeginStep action _) = trans (cong isLifecycleAction action) Refl
r247PaperActivationLifecycle (PaperIterStep action _) = trans (cong isLifecycleAction action) Refl
r247PaperActivationLifecycle (PaperFinishStep action _) = trans (cong isLifecycleAction action) Refl
