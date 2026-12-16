module DGamma.CP5L3R29RemoveTailNoRecovery

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R29RemoveNotRecovery
import DGamma.CP5L3R29RemoveTail

%default total
%unbound_implicits off

public export
0 l3r29RemoveTailNoRecovery :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  {parent : name} -> {tail : Transitions first end} ->
  L3R29RemoveTail tail -> NoParentRecovery parent tail
l3r29RemoveTailNoRecovery L3R29RemoveEnd = NoParentRecoveryEnd
l3r29RemoveTailNoRecovery (L3R29RemoveNext edge tail removed removes later) =
  NoParentRecoveryStep edge tail (l3r29RemoveNotRecovery {edge} removes)
    (l3r29RemoveTailNoRecovery later)
