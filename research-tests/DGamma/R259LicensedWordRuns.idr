module DGamma.R259LicensedWordRuns

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259StepRefusal
import DGamma.R259StepAdvance
import DGamma.R259StepCursor
import DGamma.R259RootRun
import DGamma.R259HeadLicense
import DGamma.R259LicensedCursorNotRefused
import DGamma.R259StepWhenLicensed
import DGamma.R259LicensedStepReadback
import DGamma.R259LicensedWord
import DGamma.R259WordRun
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 r259LicensedWordRuns : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  (word : List (Action name key value world error, RuleTag)) -> R259LicensedWord word packet ->
  (run : R259RootRun (length word) packet) -> R259WordRun word run
r259LicensedWordRuns [] R259LicensedNil R259RunDone = R259WordRunNil
r259LicensedWordRuns (_ :: _) (R259LicensedCons license _) (R259RunRefused stop _) =
  void (r259LicensedCursorNotRefused license stop)
r259LicensedWordRuns {protocol} {nameEq} {keyEq} {root} {component} {packet}
    ((request, tag) :: rest) (R259LicensedCons license later) (R259RunAdvanced step observed runTail) =
  case r259LicensedStepReadback license step of
    (exactAction, exactTag, _) => R259WordRunCons step observed runTail exactAction exactTag
      (r259LicensedWordRuns rest
        (replace {p = \advanced => R259LicensedWord rest (nextRoot advanced)}
          (sym (uniqueChoice (r259StepWhenLicensed license))) later) runTail)
  where
    0 uniqueChoice : (selected : (other : R259StepAdvance packet **
      r259StepCursor protocol nameEq keyEq root component packet = Right other)) -> step = DPair.fst selected
    uniqueChoice (_ ** otherObserved) = case trans (sym observed) otherObserved of Refl => Refl
