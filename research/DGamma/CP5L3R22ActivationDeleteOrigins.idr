module DGamma.CP5L3R22ActivationDeleteOrigins

import DGamma.Coeffects
import DGamma.CP3
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Every row remaining after native deletion already existed at a different
||| key. The uniqueness premise is essential: native delete removes one row.
public export
0 l3r22ActivationDeleteOrigins :
  {name : Type} -> (nameEq : DecEq name) -> (actor : name) ->
  (rows : List (name, RegistrationActivation name)) -> UniqueKeys (map fst rows) ->
  ( UniqueKeys (map fst (deleteParentActivation @{nameEq} actor rows)),
    (query : name) -> (activation : RegistrationActivation name) ->
      Elem (query, activation) (deleteParentActivation @{nameEq} actor rows) ->
      (Elem (query, activation) rows, Not (query = actor)) )
l3r22ActivationDeleteOrigins nameEq actor [] UniqueNil = (UniqueNil, \_, _, source => absurd source)
l3r22ActivationDeleteOrigins {name} nameEq actor ((candidate, old) :: rest)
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
      ( UniqueKeys (map fst (deleteParentActivation @{nameEq} actor ((headName, old) :: rest))),
        (query : name) -> (activation : RegistrationActivation name) ->
          Elem (query, activation) (deleteParentActivation @{nameEq} actor ((headName, old) :: rest)) ->
          (Elem (query, activation) ((headName, old) :: rest), Not (query = actor)) )
    observed _ (Yes Refl) exact absent = rewrite exact in
      (uniqueRest, \query, activation, source =>
        (There source, \same => absent (replace {p = \n => Elem n (map fst rest)} same (elemKey source))))
    observed headName (No distinct) exact absent = rewrite exact in
      case l3r22ActivationDeleteOrigins nameEq actor rest uniqueRest of
        (uniqueTail, tailOrigins) =>
          (UniqueCons (\hit => case keyEntry (deleteParentActivation @{nameEq} actor rest) headName hit of
              (activation ** member) => absent (elemKey (fst (tailOrigins headName activation member)))) uniqueTail,
           classify headName distinct tailOrigins)
      where
        0 classify : (headName : name) -> Not (actor = headName) ->
          ((query : name) -> (activation : RegistrationActivation name) ->
            Elem (query, activation) (deleteParentActivation @{nameEq} actor rest) ->
            (Elem (query, activation) rest, Not (query = actor))) ->
          (query : name) -> (activation : RegistrationActivation name) ->
          Elem (query, activation) ((headName, old) :: deleteParentActivation @{nameEq} actor rest) ->
          (Elem (query, activation) ((headName, old) :: rest), Not (query = actor))
        classify _ distinct _ _ _ Here = (Here, \same => distinct (sym same))
        classify _ distinct prior query activation (There later) = case prior query activation later of
          (source, apart) => (There source, apart)
