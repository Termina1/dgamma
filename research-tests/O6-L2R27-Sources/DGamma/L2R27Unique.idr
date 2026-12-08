module DGamma.L2R27Unique

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program
import DGamma.L2R27Native
import Data.Fin
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Five distinct genuine births over the entire empty-origin run.
export
0 registeredBirthOrdinal : (selected, slot : Nat) ->
  (0 actual : rawInsertionNameAt Nat Bool Unit String (\key => Unit) slot registeredRun = Just selected) ->
  slot = (case selected of 0 => 0; 1 => 2; 2 => 4; 4 => 10; _ => 11)
registeredBirthOrdinal selected Z actual = case actual of Refl => Refl
registeredBirthOrdinal selected (S Z) actual = case actual of Refl impossible
registeredBirthOrdinal selected (S (S Z)) actual = case actual of Refl => Refl
registeredBirthOrdinal selected (S (S (S Z))) actual = case actual of Refl impossible
registeredBirthOrdinal selected (S (S (S (S Z)))) actual = case actual of Refl => Refl
registeredBirthOrdinal selected (S (S (S (S (S Z))))) actual = case actual of Refl impossible
registeredBirthOrdinal selected (S (S (S (S (S (S Z)))))) actual = case actual of Refl impossible
registeredBirthOrdinal selected (S (S (S (S (S (S (S Z))))))) actual = case actual of Refl impossible
registeredBirthOrdinal selected (S (S (S (S (S (S (S (S Z)))))))) actual = case actual of Refl impossible
registeredBirthOrdinal selected (S (S (S (S (S (S (S (S (S Z))))))))) actual = case actual of Refl impossible
registeredBirthOrdinal selected (S (S (S (S (S (S (S (S (S (S Z)))))))))) actual = case actual of Refl => Refl
registeredBirthOrdinal selected (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) actual = case actual of Refl => Refl
registeredBirthOrdinal selected (S (S (S (S (S (S (S (S (S (S (S (S later)))))))))))) actual = case actual of Refl impossible
