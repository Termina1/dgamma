module DGamma.CP5L3R8WalkDiscardAncestry

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R6ScannerDiscardOrigin
import DGamma.CP5L3R8CompareDiscardParents
import DGamma.CP5L3R8DiscardAncestry
import DGamma.CP5L3R8DiscardCut
import DGamma.CP5L3R8DiscardParentOrder
import DGamma.CP5L3R8EarlierDiscardOrigins
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Control.Relation
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow both genuine discard ancestries until one native root or retained
||| birth decides the comparison at that level. Strict left descent pays for
||| every recursive call; strict right descent is also preserved in the output.
||| No arbitrary depth, caller comparator, or coupled-current-cell premise.
export
0 l3r8WalkDiscardAncestry :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {leftFirst, leftEnd, rightFirst, rightEnd : SystemState name key value world error} ->
  (left : Transitions leftFirst leftEnd) -> (right : Transitions rightFirst rightEnd) ->
  (mapping : RegistrationGenerationBijection name) ->
  (roots : ExternalRootBirthCorrespondence mapping Z left Z right) ->
  (registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right) ->
  (premisesL : CanonicalizationPremises name key world error value protocol nameEq keyEq left) ->
  (premisesR : CanonicalizationPremises name key world error value protocol nameEq keyEq right) ->
  (0 uniqueL : UniqueRawNameInsertions name key world error value nameEq keyEq left) ->
  (0 uniqueR : UniqueRawNameInsertions name key world error value nameEq keyEq right) ->
  {stampL, stampR : RegistrationGeneration name} ->
  DeletedGenerationClassification name key world error value nameEq left stampL ->
  DeletedGenerationClassification name key world error value nameEq right stampR ->
  L3R8DiscardAncestry name key world error value nameEq left right mapping stampL stampR
l3r8WalkDiscardAncestry {name} {key} {world} {error} {value}
  nameEq keyEq protocol left right mapping roots registrations premisesL premisesR uniqueL uniqueR
  {stampL} closedL closedR =
  walk (S (generationBirthOrdinal stampL)) reflexive closedL closedR
  where
    0 compareStamps : (a, b : RegistrationGeneration name) -> Dec (a = b)
    compareStamps (MkRegistrationGeneration x i) (MkRegistrationGeneration y j) =
      case decEq @{nameEq} x y of
        No different => No (\same => different (cong generationName same))
        Yes sameName => case decEq @{the (DecEq Nat) %search} i j of
          No different => No (\same => different (cong generationBirthOrdinal same))
          Yes sameOrdinal => Yes (cong2 MkRegistrationGeneration sameName sameOrdinal)

    0 walk : (fuel : Nat) -> {stepL, stepR : RegistrationGeneration name} ->
      (0 bound : LT (generationBirthOrdinal stepL) fuel) ->
      DeletedGenerationClassification name key world error value nameEq left stepL ->
      DeletedGenerationClassification name key world error value nameEq right stepR ->
      L3R8DiscardAncestry name key world error value nameEq left right mapping stepL stepR
    walk Z bound _ _ = void (succNotLTEzero bound)
    walk (S fuel) bound clsL clsR =
      case l3r8EarlierDiscardOrigins nameEq mapping registrations clsL clsR of
        (originL, originR) =>
          case l3r8CompareDiscardParents nameEq keyEq left right mapping roots registrations uniqueL uniqueR originL originR of
            Right resolved => L3R8ReachedBirthComparison
              (MkL3R8DiscardCut clsL originL (l3r8DiscardParentOrder nameEq keyEq protocol left premisesL uniqueL clsL originL))
              (MkL3R8DiscardCut clsR originR (l3r8DiscardParentOrder nameEq keyEq protocol right premisesR uniqueR clsR originR))
              resolved
            Left (priorL, priorR) => L3R8DescendBothDiscards
              (MkL3R8DiscardCut clsL originL (l3r8DiscardParentOrder nameEq keyEq protocol left premisesL uniqueL clsL originL))
              (MkL3R8DiscardCut clsR originR (l3r8DiscardParentOrder nameEq keyEq protocol right premisesR uniqueR clsR originR))
              (compareStamps (generationForward mapping (activationParentGeneration (discardActivation originL)))
                (activationParentGeneration (discardActivation originR)))
              (walk fuel (transitive (l3r8DiscardParentOrder nameEq keyEq protocol left premisesL uniqueL clsL originL)
                (fromLteSucc bound)) priorL priorR)
