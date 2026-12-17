module DGamma.R266ResidualPrefix

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R266CoreSites
import DGamma.R266NativeAdvance
import DGamma.R266PairRefusal
import Decidable.Equality

%default total
%unbound_implicits off

||| Try a width of the actual residual core, stopping at its first local
||| refusal. Every successful node recurses on its own returned cursor and
||| the literal source tail. Zero means the requested width was consumed.
public export
data R266ResidualPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (owner : name) -> Transitions start bound -> Nat -> Type where
  R266WidthDone :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
    {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    {core : Transitions start bound} ->
    R266CoreSites core (cursorTrace (rootCursor old)) (S position) -> R266ResidualPrefix old owner core Z
  R266WidthStop :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final, start, middle, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root, owner : name} -> {component : Component key value world error} -> {origin, position, width : Nat} ->
    {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    {edge : Transition start middle} -> {rest : Transitions middle bound} ->
    R266CoreSites (MoreTransitions edge rest) (cursorTrace (rootCursor old)) (S position) ->
    (head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite old))) (transitionAction edge)) ->
    (0 tag : transitionTag (suffixHead head) = transitionTag edge) ->
    R266PairRefusal nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite old))) (suffixHead head) ->
    R266ResidualPrefix old owner (MoreTransitions edge rest) (S width)
  R266WidthMove :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
    {initial, final, start, middle, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
    {root, owner : name} -> {component : Component key value world error} -> {origin, position, width : Nat} ->
    {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
    {edge : Transition start middle} -> {rest : Transitions middle bound} ->
    R266CoreSites (MoreTransitions edge rest) (cursorTrace (rootCursor old)) (S position) ->
    (head : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite old))) (transitionAction edge)) ->
    (0 tag : transitionTag (suffixHead head) = transitionTag edge) ->
    (advance : R266NativeAdvance old head) ->
    R266ResidualPrefix (returnedRoot advance) owner rest width ->
    R266ResidualPrefix old owner (MoreTransitions edge rest) (S width)
