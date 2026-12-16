module DGamma.L2R60OwnerPutsCommute

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R60OwnerPutOther
import DGamma.L2R60OwnerPutSelf

%default total
%unbound_implicits off

||| Distinct owner writes commute in the production effect relation:
||| exact world and complete ordered bindings at EVERY name.
export
0 ownerPutsCommute : (left, right : Nat) -> (0 distinct : Not (left = right)) ->
  (leftTable, rightTable : CoeffectContext Bool (\_ => Unit)) ->
  (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
  EffectStateRelated (snd fixtureDictionaries)
    (setEffectTable @{fst fixtureDictionaries} left leftTable (setEffectTable @{fst fixtureDictionaries} right rightTable origin))
    (setEffectTable @{fst fixtureDictionaries} right rightTable (setEffectTable @{fst fixtureDictionaries} left leftTable origin))
ownerPutsCommute left right distinct leftTable rightTable origin = MkEffectStateRelated Refl (\name => cong bindings (at name))
  where
    lhs, rhs : EffectState Nat Bool (\_ => Unit) Unit
    lhs = setEffectTable @{fst fixtureDictionaries} left leftTable (setEffectTable @{fst fixtureDictionaries} right rightTable origin)
    rhs = setEffectTable @{fst fixtureDictionaries} right rightTable (setEffectTable @{fst fixtureDictionaries} left leftTable origin)
    0 at : (name : Nat) -> effectTables lhs name = effectTables rhs name
    at name = case decEq @{fst fixtureDictionaries} name left of
      Yes isLeft => replace {p = \n => effectTables lhs n = effectTables rhs n} (sym isLeft)
        (trans (ownerPutSelf left leftTable (setEffectTable @{fst fixtureDictionaries} right rightTable origin))
          (sym (trans (ownerPutOther left right distinct rightTable (setEffectTable @{fst fixtureDictionaries} left leftTable origin))
            (ownerPutSelf left leftTable origin))))
      No apartLeft => case decEq @{fst fixtureDictionaries} name right of
        Yes isRight => replace {p = \n => effectTables lhs n = effectTables rhs n} (sym isRight)
          (trans (trans (ownerPutOther right left (\same => distinct (sym same)) leftTable
            (setEffectTable @{fst fixtureDictionaries} right rightTable origin)) (ownerPutSelf right rightTable origin))
            (sym (ownerPutSelf right rightTable (setEffectTable @{fst fixtureDictionaries} left leftTable origin))))
        No apartRight => trans (trans (ownerPutOther name left apartLeft leftTable
          (setEffectTable @{fst fixtureDictionaries} right rightTable origin)) (ownerPutOther name right apartRight rightTable origin))
          (sym (trans (ownerPutOther name right apartRight rightTable
            (setEffectTable @{fst fixtureDictionaries} left leftTable origin)) (ownerPutOther name left apartLeft leftTable origin)))
