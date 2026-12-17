module DGamma.CP5L3R29RemoveWordDiscipline

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R29RemoveTail
import DGamma.CP5L3R29RemoveWord
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the supplied native Remove-only word, producing both the semantic
||| suffix restriction and CP3 discipline on precisely that checked tape.
public export
0 l3r29RemoveWordDiscipline :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {tape : Transitions first end} ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  L3R29RemoveWord word -> L3R7CheckedWord nameEq keyEq word tape ->
  (L3R29RemoveTail tape, RegistrationDiscipline protocol nameEq tape)
l3r29RemoveWordDiscipline protocol L3R29EmptyRemovals L3R7CheckedEnd =
  (L3R29RemoveEnd, RegistrationDisciplineEnd)
l3r29RemoveWordDiscipline {nameEq} {keyEq} {first} protocol (L3R29PrependRemove removed more)
  (L3R7CheckedNext {middle} _ tag checked _ tail nativeTail) =
    case l3r29RemoveWordDiscipline protocol more nativeTail of
      (restriction, discipline) =>
        (L3R29RemoveNext
          (Fired {before = first} {afterState = middle} nameEq keyEq (ORemove removed) tag checked)
          tail removed Refl restriction,
         RegistrationDisciplineStep
          (Fired {before = first} {afterState = middle} nameEq keyEq (ORemove removed) tag checked)
          tail () discipline)
