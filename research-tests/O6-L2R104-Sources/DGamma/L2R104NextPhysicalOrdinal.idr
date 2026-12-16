module DGamma.L2R104NextPhysicalOrdinal

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth

%default total
%unbound_implicits off

||| The next requested position is the tail entrance, regardless of
||| whether there is an edge there or what its actual label is.
export
0 nextPhysicalOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 start, end : SystemState name key value world error} -> {0 original : Transitions start end} -> {0 slot : Nat} ->
  (hit : RootBirthAt original slot) -> (five : FiveBeforeBirth hit) -> S slot = predecessorOrdinal five + 6
nextPhysicalOrdinal hit five = trans (cong S (sym (trans (ordinalDistance five) (rootAtSlot hit))))
  (plusSuccRightSucc (predecessorOrdinal five) 5)
