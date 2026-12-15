module DGamma.R262ExteriorExcludesClear

import DGamma.Calculus
import DGamma.CP3
import DGamma.R262ExteriorViolation

%default total
%unbound_implicits off

||| An obstruction rules out the exterior condition on this exact segment;
||| it does not rule out a longer body with a different end cut.
public export
0 r262ExteriorExcludesClear : {name, key, world, error : Type} -> {value : key -> Type} ->
  {owner : name} -> {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  R262ExteriorViolation owner trace -> Not (NoLifecycleBy owner trace)
r262ExteriorExcludesClear (R262ExteriorHere _ _ life owned) (NoLifecycleByStep _ _ skips _) = skips life owned
r262ExteriorExcludesClear (R262ExteriorLater _ _ _ later) (NoLifecycleByStep _ _ _ clear) =
  r262ExteriorExcludesClear later clear
