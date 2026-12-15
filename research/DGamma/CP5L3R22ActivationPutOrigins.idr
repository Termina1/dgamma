module DGamma.CP5L3R22ActivationPutOrigins

import DGamma.Coeffects
import DGamma.CP3
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Membership provenance for the actual put, not a lookup equation. A row is
||| the newly assigned pair or an authentic row at a different key. Keys stay
||| unique; this is what rules out keeping an older marker of the same parent.
public export
0 l3r22ActivationPutOrigins :
  {name : Type} -> (nameEq : DecEq name) ->
  (actor : name) -> (fresh : RegistrationActivation name) ->
  (rows : List (name, RegistrationActivation name)) ->
  UniqueKeys (map fst rows) ->
  ( UniqueKeys (map fst (putParentActivation @{nameEq} actor fresh rows)),
    (query : name) -> (activation : RegistrationActivation name) ->
      Elem (query, activation) (putParentActivation @{nameEq} actor fresh rows) ->
      Either ((query, activation) = (actor, fresh))
        (Elem (query, activation) rows, Not (query = actor)) )
l3r22ActivationPutOrigins nameEq actor fresh [] UniqueNil =
  (UniqueCons (\found => absurd found) UniqueNil, classify)
  where
    0 classify : (query : name) -> (activation : RegistrationActivation name) ->
      Elem (query, activation) [(actor, fresh)] ->
      Either ((query, activation) = (actor, fresh)) (Elem (query, activation) [], Not (query = actor))
    classify _ _ Here = Left Refl
    classify _ _ (There later) = absurd later
l3r22ActivationPutOrigins {name} nameEq actor fresh ((candidate, old) :: rest)
  (UniqueCons headAbsent uniqueRest) =
    observed candidate (decEq @{nameEq} actor candidate) Refl headAbsent
  where
    0 elemKey : {table : List (name, RegistrationActivation name)} ->
      {query : name} -> {activation : RegistrationActivation name} ->
      Elem (query, activation) table -> Elem query (map fst table)
    elemKey {table = _ :: _} Here = Here
    elemKey {table = _ :: _} (There later) = There (elemKey later)

    0 keyEntry : (table : List (name, RegistrationActivation name)) -> (query : name) ->
      Elem query (map fst table) -> (activation : RegistrationActivation name ** Elem (query, activation) table)
    keyEntry [] _ member = absurd member
    keyEntry ((_, activation) :: _) _ Here = (activation ** Here)
    keyEntry (_ :: remaining) query (There later) = case keyEntry remaining query later of
      (activation ** source) => (activation ** There source)

    0 observed : (headName : name) -> (seen : Dec (actor = headName)) -> decEq @{nameEq} actor headName = seen ->
      Not (Elem headName (map fst rest)) ->
      ( UniqueKeys (map fst (putParentActivation @{nameEq} actor fresh ((headName, old) :: rest))),
        (query : name) -> (activation : RegistrationActivation name) ->
          Elem (query, activation) (putParentActivation @{nameEq} actor fresh ((headName, old) :: rest)) ->
          Either ((query, activation) = (actor, fresh))
            (Elem (query, activation) ((headName, old) :: rest), Not (query = actor)) )
    observed _ (Yes Refl) exact absent = rewrite exact in
      (UniqueCons absent uniqueRest, classify absent)
      where
        0 classify : Not (Elem actor (map fst rest)) ->
          (query : name) -> (activation : RegistrationActivation name) ->
          Elem (query, activation) ((actor, fresh) :: rest) ->
          Either ((query, activation) = (actor, fresh))
            (Elem (query, activation) ((actor, old) :: rest), Not (query = actor))
        classify _ _ _ Here = Left Refl
        classify absent query _ (There later) = Right
          (There later, \same => absent (replace {p = \n => Elem n (map fst rest)} same (elemKey later)))
    observed headName (No distinct) exact absent = rewrite exact in
      case l3r22ActivationPutOrigins nameEq actor fresh rest uniqueRest of
        (uniqueTail, tailOrigins) =>
          (UniqueCons (\hit => case keyEntry (putParentActivation @{nameEq} actor fresh rest) headName hit of
              (activation ** member) => case tailOrigins headName activation member of
                Left equalPair => distinct (sym (cong fst equalPair))
                Right (source, _) => absent (elemKey source)) uniqueTail,
           classify headName distinct tailOrigins)
      where
        0 classify : (headName : name) -> Not (actor = headName) ->
          ((query : name) -> (activation : RegistrationActivation name) ->
            Elem (query, activation) (putParentActivation @{nameEq} actor fresh rest) ->
            Either ((query, activation) = (actor, fresh)) (Elem (query, activation) rest, Not (query = actor))) ->
          (query : name) -> (activation : RegistrationActivation name) ->
          Elem (query, activation) ((headName, old) :: putParentActivation @{nameEq} actor fresh rest) ->
          Either ((query, activation) = (actor, fresh))
            (Elem (query, activation) ((headName, old) :: rest), Not (query = actor))
        classify _ distinct _ _ _ Here = Right (Here, \same => distinct (sym same))
        classify _ distinct prior query activation (There later) = case prior query activation later of
          Left inserted => Left inserted
          Right (source, apart) => Right (There source, apart)
