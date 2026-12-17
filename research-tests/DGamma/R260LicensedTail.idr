module DGamma.R260LicensedTail

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259HeadLicense
import DGamma.R259PhysicalWord
import DGamma.R259StepAdvance
import DGamma.R259StepRefusal
import DGamma.R259StepCursor
import DGamma.R259StepWhenLicensed
import DGamma.R260StepTailWordTarget
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the very R259 success selected by the head license. The untouched
||| tail begins one cell after its new root, at the same absolute indices.
public export
0 r260LicensedTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} -> {tag : RuleTag} -> {word : List (Action name key value world error, RuleTag)} ->
  (license : R259HeadLicense old request tag) ->
  R259PhysicalWord (cursorTrace (rootCursor old)) (S (S position)) word ->
  R259PhysicalWord (cursorTrace (rootCursor (nextRoot (DPair.fst (r259StepWhenLicensed license))))) (S (S position)) word
r260LicensedTail {position} old license rest =
  r260StepTailWordTarget old (DPair.fst (r259StepWhenLicensed license)) (atStart (S (S position))) rest
  where
    0 atStart : (n : Nat) -> LTE n n
    atStart Z = LTEZero
    atStart (S n) = LTESucc (atStart n)
