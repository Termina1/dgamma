module DGamma.CP5L3R15PlainDisciplineStep

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15PopCursor
import Decidable.Equality
import DGamma.CP5L3R15NonBirth

%default total
%unbound_implicits off

public export
0 l3r15PlainDisciplineStep : {before, afterState, end : SystemState Nat Void (const Unit) Unit Void} ->
  {action : Action Nat Void (const Unit) Unit Void} ->
  (protocol : RegistrationProtocol Void (const Unit) Unit Void) -> (nameEq : DecEq Nat) ->
  (suffix : Transitions afterState end) -> L3R15NonBirth action ->
  RegistrationStepDiscipline protocol nameEq action before suffix
l3r15PlainDisciplineStep _ _ _ PlainRetire = ()
l3r15PlainDisciplineStep _ _ _ PlainRemove = ()
l3r15PlainDisciplineStep _ _ _ PlainBegin = ()
l3r15PlainDisciplineStep _ _ _ PlainAdvance = ()
l3r15PlainDisciplineStep _ _ _ PlainDivert = ()
l3r15PlainDisciplineStep _ _ _ PlainLeave = ()
l3r15PlainDisciplineStep _ _ _ PlainUnload = ()
