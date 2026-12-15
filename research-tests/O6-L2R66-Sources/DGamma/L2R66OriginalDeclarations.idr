module DGamma.L2R66OriginalDeclarations

import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import Data.Fin
import Data.Maybe
import Data.Nat
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Equality.Core
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R41ReleasePhase
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R66DeclarationRoster

%default total
%unbound_implicits off

||| Normalize this read-only projection on the input's authentic original
||| endpoint; the normalizer's returned endpoint is not unfolded here.
export
0 originalDeclarations :
  declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (bindings (registry (publishingRootCut 2))) = [(5, [False]), (4, [True]), (3, []), (0, [])]
originalDeclarations = Refl
