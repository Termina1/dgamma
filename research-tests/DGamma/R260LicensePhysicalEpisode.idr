module DGamma.R260LicensePhysicalEpisode

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259ActivationKind
import DGamma.R259ActivationWord
import DGamma.R259HeadLicense
import DGamma.R259LicensedWord
import DGamma.R259PhysicalWord
import DGamma.R259StepAdvance
import DGamma.R259StepRefusal
import DGamma.R259StepCursor
import DGamma.R259StepWhenLicensed
import DGamma.R260LicenseMeasured
import DGamma.R260LicensedTail
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce all reached licenses from a physical source region and its
||| grammar. The only recursive input is the strict grammar tail, observed
||| again on the cursor that R259 actually returned.
public export
0 r260LicensePhysicalEpisode : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, actor : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  Not (actor = root) -> {opened : Bool} -> {word : List (Action name key value world error, RuleTag)} ->
  R259ActivationWord actor opened word -> R259PhysicalWord (cursorTrace (rootCursor packet)) (S position) word ->
  R259LicensedWord word packet
r260LicensePhysicalEpisode {actor} packet distinct (R259WordBegin grammar) (R259PhysicalCons head rest) =
  R259LicensedCons (r260LicenseMeasured packet (R259Begin actor) distinct head)
    (r260LicensePhysicalEpisode
      (nextRoot (DPair.fst (r259StepWhenLicensed (r260LicenseMeasured packet (R259Begin actor) distinct head))))
      distinct grammar (r260LicensedTail packet (r260LicenseMeasured packet (R259Begin actor) distinct head) rest))
r260LicensePhysicalEpisode {actor} packet distinct (R259WordIter grammar) (R259PhysicalCons head rest) =
  R259LicensedCons (r260LicenseMeasured packet (R259Iter actor) distinct head)
    (r260LicensePhysicalEpisode
      (nextRoot (DPair.fst (r259StepWhenLicensed (r260LicenseMeasured packet (R259Iter actor) distinct head))))
      distinct grammar (r260LicensedTail packet (r260LicenseMeasured packet (R259Iter actor) distinct head) rest))
r260LicensePhysicalEpisode {actor} packet distinct R259WordFinish (R259PhysicalCons head _) =
  R259LicensedCons (r260LicenseMeasured packet (R259Finish actor) distinct head) R259LicensedNil
