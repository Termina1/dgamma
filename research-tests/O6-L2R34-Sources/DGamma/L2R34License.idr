module DGamma.L2R34License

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

||| Three distinct native program counters. The third is after *two* real
||| L-Iters, and its own distinct tag 2 requests the neutral program leaf.
public export
0 siblingYields :
  (ParentRegistrationYield (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) 0 (anchorComponent True) (siblingState 2),
   ParentRegistrationYield (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) 0 (anchorComponent False) (siblingState 4),
   ParentRegistrationYield (finiteSiblingProtocol [Just True, Just False, Nothing])
    (fst fixtureDictionaries) 0 (siblingProgram []) (siblingState 6))
siblingYields =
  (MkParentRegistrationYield (siblingFrame 0) Refl (registeredStep 0) [registeredStep 1, registeredStep 2]
    _ EmptyView Refl Here 0 1 Refl Refl 0 Refl Refl,
   MkParentRegistrationYield (siblingFrame 1) Refl (registeredStep 1) [registeredStep 2]
    _ EmptyView Refl (There Here) 0 1 Refl Refl 1 Refl Refl,
   MkParentRegistrationYield (siblingFrame 2) Refl (registeredStep 2) []
    _ EmptyView Refl (There (There Here)) 0 1 Refl Refl 2 Refl Refl)
