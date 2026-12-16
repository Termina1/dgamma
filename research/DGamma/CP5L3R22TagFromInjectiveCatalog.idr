module DGamma.CP5L3R22TagFromInjectiveCatalog

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R22YieldAtRetainedCut
import Decidable.Equality

%default total
%unbound_implicits off

||| Component matching determines the two actual tags IF the common catalog
||| separates successful tag outputs. CP3 does not require that condition,
||| and even an injective catalog does not make tag positions unique.
public export
0 l3r22TagFromInjectiveCatalog :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {mapping : RegistrationGenerationBijection name} ->
  {protocol : RegistrationProtocol key value world error} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {eventL, eventR : RegistrationEvent name key world error value} ->
  (pair : L3R22SurvivingMatch nameEq mapping left right eventL eventR) ->
  (disciplineL : RegistrationDiscipline protocol nameEq left) ->
  (disciplineR : RegistrationDiscipline protocol nameEq right) ->
  ((a, b : Nat) -> (component : Component key value world error) ->
    registrationCatalog protocol a = Just component -> registrationCatalog protocol b = Just component -> a = b) ->
  yieldTag (l3r22YieldAtRetainedCut (cutL pair) disciplineL) =
    yieldTag (l3r22YieldAtRetainedCut (cutR pair) disciplineR)
l3r22TagFromInjectiveCatalog {eventR} pair disciplineL disciplineR injective =
  injective (yieldTag (l3r22YieldAtRetainedCut (cutL pair) disciplineL))
    (yieldTag (l3r22YieldAtRetainedCut (cutR pair) disciplineR)) (eventComponent eventR)
    (trans (catalogYieldsComponent (l3r22YieldAtRetainedCut (cutL pair) disciplineL))
      (cong Just (matchedComponent (retainedMatch pair))))
    (catalogYieldsComponent (l3r22YieldAtRetainedCut (cutR pair) disciplineR))
