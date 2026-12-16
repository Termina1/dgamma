module DGamma.CP5L3R25RejectVestigial

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Vestigial evidence cannot refer to an older generation of this key:
||| its own current-stamp read must agree with the live query.
public export
0 l3r25RejectVestigial :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {live : GenerationEnvironment name} -> {deleted : List (RegistrationGeneration name)} ->
  {end : SystemState name key value world error} ->
  {child : name} -> {stamp : RegistrationGeneration name} ->
  lookupCurrentGeneration @{nameEq} child live = Just stamp ->
  Not (Elem stamp deleted) ->
  VestigialEndpointGeneration name key world error value nameEq keyEq live deleted child end -> Void
l3r25RejectVestigial {deleted} found retained vestigial =
  retained (replace {p = \generation => Elem generation deleted}
    (justInjective (trans (sym (vestigialGenerationCurrent vestigial)) found)) (vestigialBirthDiscarded vestigial))
