module DGamma.R269AdvanceAdmission

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R259RootCrossing
import DGamma.R265ReachedVerdict
import DGamma.R266FromActivation
import DGamma.R266FromOrchestration
import DGamma.R266NativeAdvance
import DGamma.R266PairRefusal

%default total
%unbound_implicits off

||| Admission ties the complete stored extension to a literal successful
||| producer. An arbitrary advance, even with the same returned tape and
||| counts, does not imply this relation.
public export
data R269AdvanceAdmission : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {request : Action name key value world error} ->
  {head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite old))) request} ->
  R266NativeAdvance old head -> Type where
  R269AdmitActivation : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    {request : Action name key value world error} ->
    {head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite old))) request} ->
    (node : R259RootCrossing name key world error value protocol nameEq keyEq (cursorTrace (rootCursor old))
      (beforeActionOccurrence (actualOccurrence (rootSite old))) (locatedTransition (actualOccurrence (rootSite old)))
      (suffixHead head) (suffixRest head) root) -> R269AdvanceAdmission (r266FromActivation old head node)
  R269AdmitOrchestration : {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    {request : Action name key value world error} -> {tag : RuleTag} ->
    (verdict : R265ReachedVerdict old owner request tag) ->
    {advance : R266NativeAdvance old (reachedNativeHead verdict)} ->
    (0 observed : r266FromOrchestration old verdict = Right advance) -> R269AdvanceAdmission advance
