module DGamma.CP5ExactPhysicalSuffix

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

0 sameHeadTail : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last : SystemState name key value world error} ->
  {edge : Transition first cut} -> {left, right : Transitions cut last} ->
  MoreTransitions edge left = MoreTransitions edge right -> left = right
sameHeadTail Refl = Refl

0 cancelPhysicalPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, last : SystemState name key value world error} ->
  (prior : Transitions first middle) -> {left, right : Transitions middle last} ->
  appendTransitions prior left = appendTransitions prior right -> left = right
cancelPhysicalPrefix NoTransitions same = same
cancelPhysicalPrefix (MoreTransitions _ prior) same = cancelPhysicalPrefix prior (sameHeadTail same)

||| A snoc prefix decomposition and the corresponding located edge give
||| exactly the same residual physical suffix.
export
0 exactResidualSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, before, afterState, last : SystemState name key value world error} ->
  (prior : Transitions first before) -> (edge : Transition before afterState) ->
  (available, actual : Transitions afterState last) -> {whole : Transitions first last} ->
  appendTransitions (appendTransitions prior (MoreTransitions edge NoTransitions)) available = whole ->
  appendTransitions prior (MoreTransitions edge actual) = whole -> available = actual
exactResidualSuffix prior edge available actual split located = sameHeadTail (cancelPhysicalPrefix prior
  (trans (sym (appendTransitionsAssociative prior (MoreTransitions edge NoTransitions) available)) (trans split (sym located))))

||| Prefix projection consumes the registration proof at the particular
||| located edge. The original suffix, including retirement provenance,
||| is not substituted with a proposed projected suffix.
export
0 exactRegistrationSuffix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (protocol : RegistrationProtocol key value world error) ->
  {first, cut, last : SystemState name key value world error} -> (prior : Transitions first cut) ->
  (later : Transitions cut last) -> {whole : Transitions first last} -> appendTransitions prior later = whole ->
  RegistrationDiscipline protocol ne whole -> RegistrationDiscipline protocol ne later
exactRegistrationSuffix {name} {key} {world} {error} {value} ne protocol {cut} prior later split licensed =
  carry prior (replace {p = RegistrationDiscipline protocol ne} (sym split) licensed)
  where
    0 carry : {start : SystemState name key value world error} -> (path : Transitions start cut) -> RegistrationDiscipline protocol ne (appendTransitions path later) ->
      RegistrationDiscipline protocol ne later
    carry NoTransitions arrived = arrived
    carry (MoreTransitions _ path) (RegistrationDisciplineStep _ _ _ rest) = carry path rest
