module DGamma.CP5CanonicalStablePathTransport

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalStableBirth
import DGamma.CP5CanonicalStableScope
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5CanonicalStableSlotsExact
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5UniqueRawNameInsertions
import Data.List.Elem
import Data.Nat
import Data.Nat.Order.Properties
import Decidable.Equality

%default total
%unbound_implicits off

private
0 mappedAnchor : {a, b : Type} -> (f : a -> b) -> {x : a} -> {xs : List a} -> Elem x xs -> Elem (f x) (map f xs)
mappedAnchor f Here = Here
mappedAnchor f (There later) = There (mappedAnchor f later)

||| Every physical old generation has the equal stable root/local-slot
||| address in the other original. Each side can use its own native length
||| as fuel: the rooted proofs remove any dependency on its ordinal bound.
export
0 pairedNativeOwnerAddress : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, finalL, finalR : SystemState name key value world error} ->
  (left : Transitions initial finalL) -> (right : Transitions initial finalR) ->
  (inputs : SameOrchestrationModuloGenerated ne ke left right) ->
  (births : O20PairedNativeChronologies name key world error value ne (generatedGenerationBijection inputs) left right
    (leftFinalIndex (generatedRegistrationTree inputs)) (rightFinalIndex (generatedRegistrationTree inputs))) ->
  (premisesL : CanonicalizationPremises name key world error value protocol ne ke left) ->
  (premisesR : CanonicalizationPremises name key world error value protocol ne ke right) ->
  UniqueRawNameInsertions name key world error value ne ke left ->
  UniqueRawNameInsertions name key world error value ne ke right ->
  ClosingFreeReduction name key world error value protocol ne ke left ->
  ClosingFreeReduction name key world error value protocol ne ke right ->
  (stamp : RegistrationGeneration name) -> RetainedBirthDomain left (leftChronology births) stamp ->
  slotAddressByOwner ne (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) (generationName stamp) =
  slotAddressByOwner ne (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right)
    (generationName (generationForward (generatedGenerationBijection inputs) stamp))
pairedNativeOwnerAddress {name} {key} {world} {error} {value} ne ke protocol left right inputs births premisesL premisesR
    uniqueL uniqueR reductionL reductionR stamp present =
  compareRoots (nativeBirthRooted ne ke protocol left (leftChronologyScan births) premisesL uniqueL reductionL (generationDictionary @{ne}) stamp present)
    (nativeBirthRooted ne ke protocol right (rightChronologyScan births) premisesR uniqueR reductionR (generationDictionary @{ne})
      (generationForward (generatedGenerationBijection inputs) stamp) mappedPresent)
  where
    0 mappedPresent : RetainedBirthDomain right (rightChronology births) (generationForward (generatedGenerationBijection inputs) stamp)
    mappedPresent = case present of
      Left root => Left (replace {p = Elem (generationForward (generatedGenerationBijection inputs) stamp)}
        (matchedRootBirthAnchors (externalRootGenerationsCoupled inputs)) (mappedAnchor (generationForward (generatedGenerationBijection inputs)) root))
      Right generated => Right (fst (retainedStampTransport (chronologyPairing births) stamp) generated)

    0 compareRoots :
      (path : BirthAddress ** RootedBirth (\s => rootAnchorIndex (generationDictionary @{ne}) s (rootBirthAnchors 0 left))
        (\s => retainedLink (generationDictionary @{ne}) s (leftChronology births)) stamp path) ->
      (path : BirthAddress ** RootedBirth (\s => rootAnchorIndex (generationDictionary @{ne}) s (rootBirthAnchors 0 right))
        (\s => retainedLink (generationDictionary @{ne}) s (rightChronology births))
        (generationForward (generatedGenerationBijection inputs) stamp) path) ->
      slotAddressByOwner ne (rootBirthAnchors 0 left) (leftChronology births) (transitionCount left) (generationName stamp) =
      slotAddressByOwner ne (rootBirthAnchors 0 right) (rightChronology births) (transitionCount right)
        (generationName (generationForward (generatedGenerationBijection inputs) stamp))
    compareRoots (pathL ** rootedL) (pathR ** rootedR) = trans
      (nativeSlotAddressReadsGeneration ne left (leftChronology births) (leftChronologyScan births) uniqueL stamp present)
      (trans (rootedBirthReadsBack (transitionCount left) (lteSuccLeft (nativeDomainOrdinalBound left (leftChronologyScan births) stamp present)) rootedL)
        (trans sameAtLargeFuel (trans (sym (rootedBirthReadsBack (transitionCount right) (lteSuccLeft
          (nativeDomainOrdinalBound right (rightChronologyScan births) (generationForward (generatedGenerationBijection inputs) stamp) mappedPresent)) rootedR))
          (sym (nativeSlotAddressReadsGeneration ne right (rightChronology births) (rightChronologyScan births) uniqueR
            (generationForward (generatedGenerationBijection inputs) stamp) mappedPresent)))))
      where
        0 sameAtLargeFuel : Just pathL = Just pathR
        sameAtLargeFuel = trans (sym (rootedBirthReadsBack (transitionCount left + transitionCount right)
          (transitive (lteSuccLeft (nativeDomainOrdinalBound left (leftChronologyScan births) stamp present)) (lteAddRight (transitionCount left))) rootedL))
          (trans (nativeBirthAddressesAgree inputs uniqueL uniqueR births (generationDictionary @{ne}) (transitionCount left + transitionCount right) stamp)
            (rootedBirthReadsBack (transitionCount left + transitionCount right)
              (transitive (lteSuccLeft (nativeDomainOrdinalBound right (rightChronologyScan births)
                (generationForward (generatedGenerationBijection inputs) stamp) mappedPresent))
                (replace {p = LTE (transitionCount right)} (plusCommutative (transitionCount right) (transitionCount left))
                  (lteAddRight (transitionCount right)))) rootedR))
