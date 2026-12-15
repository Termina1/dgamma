module DGamma.CP5L3R14NoBirthAccountingLaws

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import Data.List.Elem

%default total
%unbound_implicits off

||| If the actual target has no generated births, every source generation
||| must be on the actual withdrawal list. Reuse its classifier from the
||| checked reduction tree; the canonical-origin fields have empty domains.
public export
0 l3r14NoBirthAccountingLaws : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, originalFinal, canonicalFinal : SystemState name key value world error} ->
  {original : Transitions initial originalFinal} -> {canonical : Transitions initial canonicalFinal} ->
  {withdrawn : List (RegistrationGeneration name)} ->
  (tree : CanonicalRegistrationCorrespondence original canonical withdrawn) ->
  (occurrences : ActionRegistrationReplayCorrespondence name key world error value original canonical) ->
  ({child, parent : name} -> {component : Component key value world error} ->
    LocatedGeneratedRegistration child parent component canonical -> Void) ->
  CanonicalReplayAccountingLaws name key world error value original canonical withdrawn occurrences
l3r14NoBirthAccountingLaws tree occurrences noBirth = MkCanonicalReplayAccountingLaws
  (\birth => case originalRegistrationAccounted tree birth of
    Left removed => Left removed
    Right (canonicalBirth ** sameGeneration) => void (noBirth canonicalBirth))
  (\left, right, eq => void (noBirth left))
  (\stamp, member => case withdrawnRegistrationRemoved tree stamp member of
    (parent ** component ** birth ** (exact, removed)) =>
      (parent ** component ** birth ** (exact, \otherParent, otherComponent, otherBirth, same => noBirth otherBirth)))
