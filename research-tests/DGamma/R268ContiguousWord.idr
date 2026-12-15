module DGamma.R268ContiguousWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.R239PhysicalTail
import DGamma.R259PhysicalWord
import DGamma.R268ContiguousRibbon
import DGamma.R268ImageRibbon
import DGamma.R268RibbonWord

%default total
%unbound_implicits off

||| Forget the separately stored ordinals only after proving they are the
||| next consecutive slots. Use the same typed occurrence at every slot.
public export
0 r268ContiguousWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {left : Nat} -> {points : List Nat} -> {ribbon : R268ImageRibbon tape (left :: points)} ->
  R268ContiguousRibbon ribbon -> R259PhysicalWord tape left (r268RibbonWord ribbon)
r268ContiguousWord (R268ContiguousLast site) = R259PhysicalCons site R259PhysicalNil
r268ContiguousWord {tape} (R268ContiguousNext {tail} site adjacent later) =
  R259PhysicalCons site (replace {p = \at => R259PhysicalWord tape at (r268RibbonWord tail)}
    (sym adjacent) (r268ContiguousWord later))
