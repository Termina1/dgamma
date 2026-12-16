module DGamma.L2R34Release

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R34License
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30ReleaseBraid
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native AB source tail from the state reached by the second Retire.
||| Root4 reacquires A's True provision; Root5 takes False after B.
public export
0 siblingOriginalRoute : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
  (fst fixtureDictionaries) (snd fixtureDictionaries) () (registry (siblingState 10))
  [1,2] [(4, anchorComponent True), (5, anchorComponent False)] (siblingState 14)
siblingOriginalRoute = ReleaseStep 1 Refl (ReleaseStep 2 Refl (ReleasesDone
  (RootStep 4 (anchorComponent True) Refl (RootStep 5 (anchorComponent False) Refl RootsDone))))
