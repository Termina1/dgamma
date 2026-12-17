module DGamma.L2R66SiblingNonownerQuiet

import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R34Native

%default total
%unbound_implicits off

||| Only owner0 executes a lifecycle step in the literal R34 stem used
||| by R54. This structural readback applies to every distinct owner.
export
0 siblingNonownerQuiet : (other : Nat) -> (0 apart : Not (the Nat 0 = other)) -> NoLifecycleBy other siblingPrefix
siblingNonownerQuiet other apart =
  NoLifecycleByStep (siblingEdge 0) _ control
  (NoLifecycleByStep (siblingEdge 1) _ (\_ => apart)
  (NoLifecycleByStep (siblingEdge 2) _ control
  (NoLifecycleByStep (siblingEdge 3) _ (\_ => apart)
  (NoLifecycleByStep (siblingEdge 4) _ control
  (NoLifecycleByStep (siblingEdge 5) _ (\_ => apart)
  (NoLifecycleByStep (siblingEdge 6) _ control
  (NoLifecycleByStep (siblingEdge 7) _ (\_ => apart)
  (NoLifecycleByStep (siblingEdge 8) _ control
  (NoLifecycleByStep (siblingEdge 9) _ control NoLifecycleByEnd)))))))))
  where
    0 control : {actor : Nat} -> False = True -> Not (actor = other)
    control Refl impossible
