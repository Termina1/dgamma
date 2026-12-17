module DGamma.CP5L3R25RejectClosingScope

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R18ClosingRow
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The chosen-map scope exception must concern the stamp actually read
||| at this endpoint, not just some discarded birth of the same raw name.
public export
0 l3r25RejectClosingScope :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {live : GenerationEnvironment name} ->
  {deleted : List (RegistrationGeneration name)} -> {end : SystemState name key value world error} ->
  {actor : name} -> {stamp : RegistrationGeneration name} ->
  lookupCurrentGeneration @{nameEq} actor live = Just stamp -> Not (Elem stamp deleted) ->
  L3R18ClosingRow nameEq live deleted end actor -> Void
l3r25RejectClosingScope {deleted} found retained closing =
  retained (replace {p = \generation => Elem generation deleted}
    (justInjective (trans (sym (currentStamp closing)) found)) (discardedStamp closing))
