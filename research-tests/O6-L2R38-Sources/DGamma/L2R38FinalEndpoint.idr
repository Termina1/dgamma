module DGamma.L2R38FinalEndpoint

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R38Root45Cells
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Two final observations give exact pointwise registry and Unit-world
||| agreement without asserting binding-list order or whole-state equality.
export
0 root45EndpointRelation : {0 aEnd, bEnd : SystemState Nat Bool (\key => Unit) Unit String} ->
  (0 left : Root45Cells aEnd) -> (0 right : Root45Cells bEnd) ->
  RegistryExtensional Nat Bool Unit String (\key => Unit) (fst fixtureDictionaries) aEnd bEnd
root45EndpointRelation {aEnd} {bEnd} left right = MkRegistryExtensional (unitSame (worldState aEnd) (worldState bEnd)) same
  where
    0 unitSame : (u, v : Unit) -> u = v
    unitSame () () = Refl
    0 same : (n : Nat) ->
      lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \k => Unit}
        @{fst fixtureDictionaries} n (registry aEnd) = lookupFiber @{fst fixtureDictionaries} n (registry bEnd)
    same n = case decEq @{fst fixtureDictionaries} n 3 of
      Yes Refl => trans (activeChild3 left) (sym (activeChild3 right))
      No distinct3 => case decEq @{fst fixtureDictionaries} n 4 of
        Yes Refl => trans (activeRoot4 left) (sym (activeRoot4 right))
        No distinct4 => case decEq @{fst fixtureDictionaries} n 5 of
          Yes Refl => trans (activeRoot5 left) (sym (activeRoot5 right))
          No distinct5 => trans (otherAfter45 left n distinct3 distinct4 distinct5)
            (sym (otherAfter45 right n distinct3 distinct4 distinct5))
