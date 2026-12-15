module DGamma.R265PairAligned

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240RootActivationPair
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R260CursorPairSplit
import Decidable.Equality

%default total
%unbound_implicits off

||| Restrict the reached bundle to the pending root and this exact head.
||| No alignment from the original source is reused at a target state.
public export
0 r265PairAligned : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} ->
  (view : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) request) ->
  AlignedTransitions name key world error value nameEq keyEq
    (MoreTransitions (locatedTransition (actualOccurrence (rootSite packet))) (MoreTransitions (suffixHead view) NoTransitions))
r265PairAligned packet view =
  r240PairAligned (cursorTrace (rootCursor packet)) (beforeActionOccurrence (actualOccurrence (rootSite packet)))
    (locatedTransition (actualOccurrence (rootSite packet))) (suffixHead view) (suffixRest view)
    (r260CursorPairSplit packet (suffixHead view) (suffixRest view) (suffixSplit view)) (cursorBundle (rootCursor packet))
