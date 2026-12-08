module DGamma.L2R34Support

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
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Least support is computed from the actual original endpoint, not from
||| an assumed inventory. The fixed-point enumeration is not the topological
||| order: Child3 is added on the next pass after its parent becomes visible.
export
0 siblingOriginalSupport :
  supportSet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (siblingState 14) = [3,0,4,5]
siblingOriginalSupport = Refl
