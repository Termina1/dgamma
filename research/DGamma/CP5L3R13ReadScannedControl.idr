module DGamma.CP5L3R13ReadScannedControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlHeadWitness
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13ReadControlHead
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Read back after an arbitrary checked prefix, with its own scan indices.
public export
0 l3r13ReadScannedControl :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {origin, source, target, end : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {start, site : Nat} -> {live, current : GenerationEnvironment name} ->
  {earlier : Transitions origin source} ->
  (step : Transition source target) -> (later : Transitions target end) ->
  {row : (Nat, Bool, RegistrationGeneration name)} ->
  GenerationTraceScan nameEq start live earlier site current ->
  L3R13ControlHeadWitness nameEq site current source (transitionAction step) row ->
  Elem row (l3r13ControlRoster nameEq start live (appendTransitions earlier (MoreTransitions step later)))
l3r13ReadScannedControl step later GenerationTraceScanEnd observed =
  leftMember (l3r13ReadControlHead observed)
  where
    0 leftMember : {entry : Type} -> {chosen : entry} -> {first, second : List entry} ->
      Elem chosen first -> Elem chosen (first ++ second)
    leftMember Here = Here
    leftMember (There tail) = There (leftMember tail)
l3r13ReadScannedControl {nameEq} {start} {live} step later
  (GenerationTraceScanStep {first} lead leading scanned) observed =
  rightMember (l3r13ControlHead nameEq start live first (transitionAction lead))
    (l3r13ReadScannedControl step later scanned observed)
  where
    0 rightMember : {entry : Type} -> {chosen : entry} -> {second : List entry} ->
      (first : List entry) -> Elem chosen second -> Elem chosen (first ++ second)
    rightMember [] at = at
    rightMember (_ :: tail) at = There (rightMember tail at)
