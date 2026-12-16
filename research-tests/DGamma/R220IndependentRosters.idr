module DGamma.R220IndependentRosters

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R65ActiveRow
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.Metatheory
import DGamma.R220NormalFormWord
import Data.List
import Data.List.Elem
import DGamma.CP5CanonicalReverseInputs
import DGamma.CP5CanonicalGuardNormalForm
import DGamma.CP5CanonicalStableSlots
import DGamma.CP5CanonicalIndependentInventory
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Effects
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220NormalFormAlphabet
import DGamma.R220NormalFormInputs
import DGamma.R220NormalFormRoster
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.Section3Example
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 pairInputsInAB : SameOrchestrationModuloGenerated pairNames pairKeys pairBA pairAB
pairInputsInAB = reverseOrchestrationInputs pairInputs

public export
0 pairCapitalInAB : NativeEpisodeInputs r174ProvisionProtocol pairInputsInAB
pairCapitalInAB = reverseEpisodeInputs pairInputs licensedPairNormalFormInputs

public export
0 pairRosterInAB : CommonGuardRoster pairInputsInAB
pairRosterInAB = commonGuardRoster pairNames pairKeys r174ProvisionProtocol pairBA pairAB pairInputsInAB pairCapitalInAB

public export
0 pairRosterInBA : CommonGuardRoster pairInputs
pairRosterInBA = commonGuardRoster pairNames pairKeys r174ProvisionProtocol pairAB pairBA pairInputs licensedPairNormalFormInputs

export
0 pairIndependentRostersSameKeyInventory :
  Permutation (commonInputStableKeys pairNames r174ProvisionProtocol pairRosterInAB (commonGuardSlots pairNames pairRosterInAB))
    (commonInputStableKeys pairNames r174ProvisionProtocol pairRosterInBA (commonGuardSlots pairNames pairRosterInBA))
pairIndependentRostersSameKeyInventory = independentRosterKeyInventory pairNames pairKeys r174ProvisionProtocol
  pairAB pairBA pairInputs licensedPairNormalFormInputs pairRosterInAB pairRosterInBA


private
0 abBirths : List PairBirth
abBirths =
  [ MkRegistrationEvent 5 4 providerComponent (MkRegistrationGeneration 5 3)
      (Just (MkRegistrationActivation (MkRegistrationGeneration 4 0) 2)) 0
  , MkRegistrationEvent 1 0 providerComponent (MkRegistrationGeneration 1 11)
      (Just (MkRegistrationActivation (MkRegistrationGeneration 0 1) 10)) 0
  ]

private
0 inputSlotsAB : GuardInputRoster pairNames pairKeys pairBA pairAB pairInputsInAB
inputSlotsAB = MkGuardInputRoster
  (o20AcceptedChronologyPairing pairNames pairBA pairAB (generatedGenerationBijection pairInputsInAB)
    (generatedRegistrationTree pairInputsInAB))
  (matchedRootProjection (sameExternalInputs pairInputsInAB)) (nativePaired pairCapitalInAB)

private
0 abBirthReadback : rightChronology (retainedBirthChronologies inputSlotsAB) = abBirths
abBirthReadback = trans (nativeActivationScanWordUnique
  (rightChronologyScan (retainedBirthChronologies inputSlotsAB))
  (leftChronologyScan (retainedBirthChronologies (orchestrationSlots pairSharedRoster)))) pairABBirthScan

private
0 supportedAB : (n : Nat) -> isSupported @{pairNames} @{pairKeys} n (r213PairCut 18) = True -> Either (n = 4) (n = 0)
supportedAB 0 _ = Right Refl
supportedAB 1 Refl impossible
supportedAB 2 Refl impossible
supportedAB 3 Refl impossible
supportedAB 4 _ = Left Refl
supportedAB (S (S (S (S (S _))))) Refl impossible

private
0 noThirdSupport : (xs : List Nat) -> ((x : Nat) -> Elem x xs -> Either (x = 4) (x = 0)) ->
  Not (Elem 4 xs) -> Not (Elem 0 xs) -> xs = []
noThirdSupport [] allowed no4 no0 = Refl
noThirdSupport (x :: xs) allowed no4 no0 = case allowed x Here of
  Left equal => void (no4 (replace {p = \n => Elem n (x :: xs)} equal Here))
  Right equal => void (no0 (replace {p = \n => Elem n (x :: xs)} equal Here))

private
0 supportTailFrom4 : (xs : List Nat) -> UniqueKeys (4 :: xs) ->
  ((x : Nat) -> Elem x xs -> Either (x = 4) (x = 0)) -> Elem 0 xs -> xs = [0]
supportTailFrom4 [] _ _ zero = void (uninhabited zero)
supportTailFrom4 (x :: xs) (UniqueCons no4 (UniqueCons noX _)) allowed zero = case allowed x Here of
  Left equal => void (no4 (replace {p = \n => Elem n (x :: xs)} equal Here))
  Right equal => cong2 (::) equal (noThirdSupport xs (\n, at => allowed n (There at)) (no4 . There)
    (\at => noX (replace {p = \n => Elem n xs} (sym equal) at)))

private
0 supportTailFrom0 : (xs : List Nat) -> UniqueKeys (0 :: xs) ->
  ((x : Nat) -> Elem x xs -> Either (x = 4) (x = 0)) -> Elem 4 xs -> xs = [4]
supportTailFrom0 [] _ _ four = void (uninhabited four)
supportTailFrom0 (x :: xs) (UniqueCons no0 (UniqueCons noX _)) allowed four = case allowed x Here of
  Left equal => cong2 (::) equal (noThirdSupport xs (\n, at => allowed n (There at))
    (\at => noX (replace {p = \n => Elem n xs} (sym equal) at)) (no0 . There))
  Right equal => void (no0 (replace {p = \n => Elem n (x :: xs)} equal Here))

private
0 supportPair : (xs : List Nat) -> UniqueKeys xs -> ((x : Nat) -> Elem x xs -> Either (x = 4) (x = 0)) ->
  Elem 4 xs -> Elem 0 xs -> Either (xs = [4,0]) (xs = [0,4])
supportPair [] _ _ four _ = void (uninhabited four)
supportPair (x :: xs) unique allowed four zero = case allowed x Here of
  Left equal => Left (cong2 (::) equal (supportTailFrom4 xs (replace {p = \n => UniqueKeys (n :: xs)} equal unique)
    (\n, at => allowed n (There at)) (skip4 (replace {p = \n => Elem (the Nat 0) (n :: xs)} equal zero))))
  Right equal => Right (cong2 (::) equal (supportTailFrom0 xs (replace {p = \n => UniqueKeys (n :: xs)} equal unique)
    (\n, at => allowed n (There at)) (skip0 (replace {p = \n => Elem (the Nat 4) (n :: xs)} equal four))))
  where
    0 skip4 : Elem (the Nat 0) (4 :: xs) -> Elem 0 xs
    skip4 (There later) = later

    0 skip0 : Elem (the Nat 4) (0 :: xs) -> Elem 4 xs
    skip0 (There later) = later

private
0 actualSupportPair : (end : PairState) -> end = r213PairCut 18 ->
  (s : SupportOrderingCapital Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys end) ->
  Either (orderedSupportNames s = [4,0]) (orderedSupportNames s = [0,4])
actualSupportPair _ Refl (MkSupportOrderingCapital xs order) = supportPair xs (orderUnique order)
  (\n, at => supportedAB n (orderSound order n at)) (orderComplete order 4 Refl) (orderComplete order 0 Refl)

private
0 readABProgram : (actor : Nat) -> Either (actor = 4) (actor = 0) ->
  (row : L3R65ActiveRow pairNames (r213PairCut 18) actor) -> activeComponent row = r174ProvisionParent
readABProgram actor (Left equal) row = case equal of
  Refl => cong fiberComponent (sym (justInjective (activeLookup row)))
readABProgram actor (Right equal) row = case equal of
  Refl => cong fiberComponent (sym (justInjective (activeLookup row)))
