module DGamma.CP5L3R14DisciplineFold

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R14DisciplineFromStep
import DGamma.CP5L3R14StepEvidence
import DGamma.CP5L3R14TapeEvidence
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Interpret the unary seed spine on the very tape that supplied its cuts.
public export
0 l3r14DisciplineFold : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  (tape : Transitions first end) -> All id (l3r14TapeEvidence protocol nameEq tape) ->
  RegistrationDiscipline protocol nameEq tape
l3r14DisciplineFold protocol nameEq NoTransitions [] = RegistrationDisciplineEnd
l3r14DisciplineFold {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (OInsert child role component) tag checked) rest) (here :: later) =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (OInsert child role component) tag checked) rest
    (l3r14DisciplineFromStep protocol nameEq (OInsert child role component) first rest here)
    (l3r14DisciplineFold protocol nameEq rest later)
l3r14DisciplineFold {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (ORetire actor) tag checked) rest) later =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (ORetire actor) tag checked) rest
    () (l3r14DisciplineFold protocol nameEq rest later)
l3r14DisciplineFold {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (ORemove actor) tag checked) rest) later =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (ORemove actor) tag checked) rest
    () (l3r14DisciplineFold protocol nameEq rest later)
l3r14DisciplineFold {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (LBegin actor) tag checked) rest) later =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (LBegin actor) tag checked) rest
    () (l3r14DisciplineFold protocol nameEq rest later)
l3r14DisciplineFold {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (LAdvance actor) tag checked) rest) later =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (LAdvance actor) tag checked) rest
    () (l3r14DisciplineFold protocol nameEq rest later)
l3r14DisciplineFold {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (LDivert actor) tag checked) rest) later =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (LDivert actor) tag checked) rest
    () (l3r14DisciplineFold protocol nameEq rest later)
l3r14DisciplineFold {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (LLeave actor) tag checked) rest) later =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (LLeave actor) tag checked) rest
    () (l3r14DisciplineFold protocol nameEq rest later)
l3r14DisciplineFold {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (LUnload actor) tag checked) rest) later =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (LUnload actor) tag checked) rest
    () (l3r14DisciplineFold protocol nameEq rest later)
