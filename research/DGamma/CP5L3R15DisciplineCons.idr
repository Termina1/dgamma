module DGamma.CP5L3R15DisciplineCons

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import Decidable.Equality

%default total
%unbound_implicits off

||| A discipline prepend on one native checked head. Both premise and
||| tail discipline are indexed by the cursor's actual cut, not by an
||| existentially chosen equal-looking state.
public export
0 l3r15DisciplineCons : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {action : Action Nat Void (const Unit) Unit Void} -> {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {end : SystemState Nat Void (const Unit) Unit Void} -> (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
  (cursor : L3R15Cursor nameEq keyEq (action :: word) end) ->
  RegistrationStepDiscipline protocol nameEq action (cutState cursor) (cutTape (l3r15PopCursor cursor)) ->
  RegistrationDiscipline protocol nameEq (cutTape (l3r15PopCursor cursor)) ->
  RegistrationDiscipline protocol nameEq (cutTape cursor)
l3r15DisciplineCons {nameEq} {keyEq} protocol
  (MkL3R15Cursor before _ (L3R7CheckedNext {middle} action tag checked _ tail _)) here rest =
    RegistrationDisciplineStep (Fired {before} {afterState = middle} nameEq keyEq action tag checked) tail here rest
