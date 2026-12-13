module DGamma.CP5L3R6ScannerClosingMetadata

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ImmutableBirthMetadataSpike
import DGamma.CP5L3R1ClassifiedBirth
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| At one exact closed stamp, the accepted scanner discard arm and the
||| canonical withdrawal classifier have the same native birth metadata.
export
0 l3r6ScannerClosingMetadata :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, finalState : SystemState name key value world error} ->
  (whole : Transitions initial finalState) -> (stamp : RegistrationGeneration name) ->
  (0 unique : UniqueRawNameInsertions name key world error value nameEq keyEq whole) ->
  (origin : L3R6ScannerDiscardOrigin name key world error value nameEq whole Z whole stamp) ->
  (classified : DeletedGenerationClassification name key world error value nameEq whole stamp) ->
  (discardParent origin, discardComponent origin) = (deletedParent classified, deletedComponent classified)
l3r6ScannerClosingMetadata {name} {key} {world} {error} {value} nameEq keyEq whole stamp unique origin classified =
  case l3r1ClassifiedInsertOccurrence classified of
    (located ** _) =>
      readChild (uniqueRawBirthMetadata name key world error value nameEq keyEq whole unique (generationName stamp)
        (ChildOf (discardParent origin)) (ChildOf (deletedParent classified))
        (discardComponent origin) (deletedComponent classified)
        (replace {p = \actor => LocatedActionOccurrence (OInsert actor (ChildOf (discardParent origin))
          (discardComponent origin)) whole} (sym (cong generationName (discardStampExact origin))) (discardChildBirth origin))
        located)
  where
    0 readChild : {p, q : name} -> {x, y : Component key value world error} ->
      (ChildOf p, x) = (ChildOf q, y) -> (p, x) = (q, y)
    readChild Refl = Refl
