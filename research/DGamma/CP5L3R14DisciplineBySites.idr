module DGamma.CP5L3R14DisciplineBySites

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R14CertifyRetirePlan
import DGamma.CP5L3R14ObserveBirthAt
import DGamma.CP5L3R14ObservedBirthEvidence
import DGamma.CP5L3R14RetirePlan
import DGamma.CP5L3R14YieldFromObserved
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Fold the ordinal observations at the native states and tags, rebuilding
||| each CP3 step at its own exact suffix, not a projected schedule.
public export
0 l3r14DisciplineBySites : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) ->
  (tape : Transitions first end) ->
  ((site : Nat) -> L3R14ObservedBirthEvidence protocol (l3r14ObserveBirthAt nameEq tape site)) ->
  RegistrationDiscipline protocol nameEq tape
l3r14DisciplineBySites protocol nameEq NoTransitions certify = RegistrationDisciplineEnd
l3r14DisciplineBySites {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (OInsert child Root component) tag checked) rest) certify =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (OInsert child Root component) tag checked)
    rest (certify Z) (l3r14DisciplineBySites protocol nameEq rest (\site => certify (S site)))
l3r14DisciplineBySites {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (OInsert child (ChildOf parent) component) tag checked) rest) certify =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (OInsert child (ChildOf parent) component) tag checked)
    rest ( l3r14YieldFromObserved protocol nameEq parent component first
             (lookupFiber @{nameEq} parent (registry first)) Refl (fst (certify Z)),
           ChildRetiredBeforeParent (retirement (l3r14RetirePlan nameEq parent child rest) Refl (snd (certify Z))))
    (l3r14DisciplineBySites protocol nameEq rest (\site => certify (S site)))
  where
    0 retirement : (observed : Maybe Nat) -> l3r14RetirePlan nameEq parent child rest = observed ->
      isJust observed = True -> ChildRetiresBeforeRecovery parent child rest
    retirement Nothing actual Refl impossible
    retirement (Just site) actual _ = l3r14CertifyRetirePlan nameEq parent child rest site actual
l3r14DisciplineBySites {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (ORetire actor) tag checked) rest) certify =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (ORetire actor) tag checked)
    rest () (l3r14DisciplineBySites protocol nameEq rest (\site => certify (S site)))
l3r14DisciplineBySites {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (ORemove actor) tag checked) rest) certify =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (ORemove actor) tag checked)
    rest () (l3r14DisciplineBySites protocol nameEq rest (\site => certify (S site)))
l3r14DisciplineBySites {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (LBegin actor) tag checked) rest) certify =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (LBegin actor) tag checked)
    rest () (l3r14DisciplineBySites protocol nameEq rest (\site => certify (S site)))
l3r14DisciplineBySites {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (LAdvance actor) tag checked) rest) certify =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (LAdvance actor) tag checked)
    rest () (l3r14DisciplineBySites protocol nameEq rest (\site => certify (S site)))
l3r14DisciplineBySites {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (LDivert actor) tag checked) rest) certify =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (LDivert actor) tag checked)
    rest () (l3r14DisciplineBySites protocol nameEq rest (\site => certify (S site)))
l3r14DisciplineBySites {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (LLeave actor) tag checked) rest) certify =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (LLeave actor) tag checked)
    rest () (l3r14DisciplineBySites protocol nameEq rest (\site => certify (S site)))
l3r14DisciplineBySites {first} protocol nameEq
  (MoreTransitions {middle} (Fired ne ke (LUnload actor) tag checked) rest) certify =
  RegistrationDisciplineStep (Fired {before = first} {afterState = middle} ne ke (LUnload actor) tag checked)
    rest () (l3r14DisciplineBySites protocol nameEq rest (\site => certify (S site)))
