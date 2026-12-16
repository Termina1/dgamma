module DGamma.CP5L3R15PlainTailDiscipline

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import Decidable.Equality
import DGamma.CP5L3R15NonBirth
import DGamma.CP5L3R15PlainDisciplineStep
import Data.List.Quantifiers

%default total
%unbound_implicits off

||| Structural discipline on an exact checked suffix known not to contain
||| a birth. The raw All is syntax only; it neither scans tagged rows nor
||| supplies native sources, which come from the actual checked spine.
public export
0 l3r15PlainTailDiscipline : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} -> {tape : Transitions first end} ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  L3R7CheckedWord nameEq keyEq ops tape -> All L3R15NonBirth ops -> RegistrationDiscipline protocol nameEq tape
l3r15PlainTailDiscipline protocol L3R7CheckedEnd [] = RegistrationDisciplineEnd
l3r15PlainTailDiscipline {nameEq} {keyEq} {first} protocol
  (L3R7CheckedNext {middle} action tag checked _ tail nativeTail) (plain :: later) =
    RegistrationDisciplineStep (Fired {before = first} {afterState = middle} nameEq keyEq action tag checked) tail
      (l3r15PlainDisciplineStep {before = first} protocol nameEq tail plain)
      (l3r15PlainTailDiscipline protocol nativeTail later)
