module DGamma.L2R60OwnerScriptsCommute

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R60OwnerWriteScript
import DGamma.L2R60OwnerScriptForeignRead
import DGamma.L2R60OwnerScriptOwnRead
import DGamma.L2R60OwnerScriptAmbient

%default total
%unbound_implicits off

||| Distinct owner scripts commute at arbitrary origins, retaining both
||| the exact ambient state and all complete ordered binding lists.
export
0 ownerScriptsCommute : (left, right : Nat) -> (0 apart : Not (left = right)) ->
  (ours, theirs : List (CoeffectContext Bool (\_ => Unit))) ->
  (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
  EffectStateRelated (snd fixtureDictionaries)
    (applyOwnerWriteScript left ours (applyOwnerWriteScript right theirs origin))
    (applyOwnerWriteScript right theirs (applyOwnerWriteScript left ours origin))
ownerScriptsCommute left right apart ours theirs origin =
  MkEffectStateRelated (trans
    (trans (ownerScriptAmbient left ours (applyOwnerWriteScript right theirs origin)) (ownerScriptAmbient right theirs origin))
    (sym (trans (ownerScriptAmbient right theirs (applyOwnerWriteScript left ours origin)) (ownerScriptAmbient left ours origin))))
    (\n => cong bindings (at n))
  where
    lhs, rhs : EffectState Nat Bool (\_ => Unit) Unit
    lhs = applyOwnerWriteScript left ours (applyOwnerWriteScript right theirs origin)
    rhs = applyOwnerWriteScript right theirs (applyOwnerWriteScript left ours origin)

    0 at : (n : Nat) -> effectTables lhs n = effectTables rhs n
    at n = case decEq @{fst fixtureDictionaries} n left of
      Yes sameLeft => replace {p = \selected => effectTables lhs selected = effectTables rhs selected} (sym sameLeft)
        (trans (ownerScriptOwnRead left ours (applyOwnerWriteScript right theirs origin) origin
          (ownerScriptForeignRead left right apart theirs origin))
          (sym (ownerScriptForeignRead left right apart theirs (applyOwnerWriteScript left ours origin))))
      No apartLeft => case decEq @{fst fixtureDictionaries} n right of
        Yes sameRight => replace {p = \selected => effectTables lhs selected = effectTables rhs selected} (sym sameRight)
          (trans (ownerScriptForeignRead right left (\clash => apart (sym clash)) ours (applyOwnerWriteScript right theirs origin))
            (sym (ownerScriptOwnRead right theirs (applyOwnerWriteScript left ours origin) origin
              (ownerScriptForeignRead right left (\clash => apart (sym clash)) ours origin))))
        No apartRight => trans (trans (ownerScriptForeignRead n left apartLeft ours (applyOwnerWriteScript right theirs origin))
          (ownerScriptForeignRead n right apartRight theirs origin))
          (sym (trans (ownerScriptForeignRead n right apartRight theirs (applyOwnerWriteScript left ours origin))
            (ownerScriptForeignRead n left apartLeft ours origin)))
