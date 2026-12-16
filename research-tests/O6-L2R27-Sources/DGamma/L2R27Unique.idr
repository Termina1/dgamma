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

||| Unique insertion positions proved from the five actual whole-trace births.
export
0 registeredUnique : UniqueRawNameInsertions Nat Bool Unit String (\key => Unit)
  (fst fixtureDictionaries) (snd fixtureDictionaries) registeredRun
registeredUnique = MkUniqueRawNameInsertions
  (\selected, leftParent, rightParent, leftComponent, rightComponent, left, right =>
    trans (toSlot selected (locatedActionOrdinal left)
      (rawInsertionNameAtLocated Nat Bool Unit String (\key => Unit) registeredRun selected leftParent leftComponent left))
      (sym (toSlot selected (locatedActionOrdinal right)
        (rawInsertionNameAtLocated Nat Bool Unit String (\key => Unit) registeredRun selected rightParent rightComponent right))))
  where
    expectedSlot : Nat -> Nat
    expectedSlot 0 = 0
    expectedSlot 1 = 2
    expectedSlot 2 = 4
    expectedSlot 4 = 10
    expectedSlot _ = 11
    0 toSlot : (selected, ordinal : Nat) ->
      (0 actual : rawInsertionNameAt Nat Bool Unit String (\key => Unit) ordinal registeredRun = Just selected) ->
      ordinal = expectedSlot selected
    toSlot 0 ordinal actual = registeredBirthOrdinal 0 ordinal actual
    toSlot 1 ordinal actual = registeredBirthOrdinal 1 ordinal actual
    toSlot 2 ordinal actual = registeredBirthOrdinal 2 ordinal actual
    toSlot 3 ordinal actual = registeredBirthOrdinal 3 ordinal actual
    toSlot 4 ordinal actual = registeredBirthOrdinal 4 ordinal actual
    toSlot (S (S (S (S (S rest))))) ordinal actual = registeredBirthOrdinal (S (S (S (S (S rest))))) ordinal actual
