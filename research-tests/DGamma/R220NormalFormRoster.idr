module DGamma.R220NormalFormRoster

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CanonicalEpisodeRoster
import DGamma.CP5CanonicalOccurrenceRoster
import DGamma.CP5CanonicalRetainedInputs
import DGamma.CP5CanonicalRootProjection
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.Metatheory
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R174O17ProvisionProtocol
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220NormalFormAlphabet
import DGamma.R220NormalFormInputs
import DGamma.R220OrderFreeInputs
import DGamma.R220PairInputCorrespondence
import DGamma.Section3Example
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

private
0 finalRoots : (n : Nat) -> (fiber : Fiber Nat ToyKey ToyValue ToyRuntime String) ->
  lookupFiber @{pairNames} n (registry (r213PairCut 18)) = Just fiber ->
  (fiberParent fiber = Root, dependencies (componentDependencies (fiberComponent fiber)) = [])
finalRoots 0 _ found = rewrite sym (justInjective found) in (Refl, Refl)
finalRoots 1 _ found = void (nothingIsNotJust found)
finalRoots 2 _ found = void (nothingIsNotJust found)
finalRoots 3 _ found = void (nothingIsNotJust found)
finalRoots 4 _ found = rewrite sym (justInjective found) in (Refl, Refl)
finalRoots (S (S (S (S (S n))))) _ found = void (nothingIsNotJust found)

private
0 noSupportEdge : {lower, upper : Nat} -> SupportEdge pairNames (r213PairCut 18) lower upper -> Void
noSupportEdge {upper} (SupportParent edge) = case trans (sym (fst (finalRoots upper (childFiber edge) (childFound edge)))) (childParent edge) of
  Refl impossible
noSupportEdge {upper} (SupportPrecedence edge) = uninhabited (replace {p = Elem (edgeKey edge)}
  (snd (finalRoots upper (consumerFiber edge) (consumerFound edge))) (consumerDeclares edge))

private
0 noSupportPath : {lower, upper : Nat} -> SupportPath pairNames (r213PairCut 18) lower upper -> Void
noSupportPath (SupportPathOne edge) = noSupportEdge edge
noSupportPath (SupportPathMore edge _) = noSupportEdge edge

private
0 listMemberComplete : (n : Nat) -> (xs : List Nat) -> listMember @{pairNames} n xs = True -> Elem n xs
listMemberComplete n [] Refl impossible
listMemberComplete n (x :: xs) kept with (decEq @{pairNames} n x)
  listMemberComplete x (x :: xs) _ | Yes Refl = Here
  listMemberComplete n (x :: xs) kept | No _ = There (listMemberComplete n xs kept)

private
0 supportComplete : (n : Nat) -> isSupported @{pairNames} @{pairKeys} n (r213PairCut 18) = True -> Elem n [4,0]
supportComplete n supported = listMemberComplete n [4,0]
  (replace {p = \xs => listMember @{pairNames} n xs = True} (fst licensedPairSupportOrder) supported)

private
0 listMemberSound : (n : Nat) -> (xs : List Nat) -> Elem n xs -> listMember @{pairNames} n xs = True
listMemberSound n (n :: xs) Here with (decEq @{pairNames} n n)
  listMemberSound n (n :: xs) Here | Yes Refl = Refl
  listMemberSound n (n :: xs) Here | No notSelf = void (notSelf Refl)
listMemberSound n (x :: xs) (There later) with (decEq @{pairNames} n x)
  listMemberSound n (n :: xs) (There later) | Yes Refl = Refl
  listMemberSound n (x :: xs) (There later) | No _ = listMemberSound n xs later

private
0 supportSound : (n : Nat) -> Elem n [4,0] -> isSupported @{pairNames} @{pairKeys} n (r213PairCut 18) = True
supportSound n member = replace {p = \xs => listMember @{pairNames} n xs = True}
  (sym (fst licensedPairSupportOrder)) (listMemberSound n [4,0] member)

||| The actual two surviving roots have no support edge (neither ancestry
||| nor an input dependency), so the common scan's stable tie order works.
public export
0 pairSupportCapital : SupportOrderingCapital Nat ToyKey ToyRuntime String ToyValue pairNames pairKeys (r213PairCut 18)
pairSupportCapital = MkSupportOrderingCapital [4,0] (MkLinearizesSupport
  {name = Nat} {key = ToyKey} {world = ToyRuntime} {error = String} {value = ToyValue}
  {nameEq = pairNames} {keyEq = pairKeys} {state = r213PairCut 18} {order = [4,0]}
  unique supportSound supportComplete
  (\_, _, path, _, _ => void (noSupportPath path)))
  where
    0 fresh : Not (Elem (the Nat 4) [0])
    fresh (There none) = uninhabited none

    0 unique : UniqueKeys (the (List Nat) [4,0])
    unique = UniqueCons fresh (UniqueCons uninhabited UniqueNil)

private
0 pick4AB : NativeSubword pairAB [LBegin 4, LAdvance 4]
pick4AB = SkipSubword (SkipSubword (TakeSubword Refl (SkipSubword (SkipSubword (TakeSubword Refl EndSubword)))))

private
0 pick4BA : NativeSubword pairBA [LBegin 4, LAdvance 4]
pick4BA = SkipSubword (SkipSubword (SkipSubword (SkipSubword (SkipSubword (SkipSubword (SkipSubword (SkipSubword
  (SkipSubword (SkipSubword (TakeSubword Refl (SkipSubword (SkipSubword (TakeSubword Refl EndSubword)))))))))))))

private
0 pick0AB : NativeSubword pairAB [LBegin 0, LAdvance 0]
pick0AB = SkipSubword (SkipSubword (SkipSubword (SkipSubword (SkipSubword (SkipSubword (SkipSubword (SkipSubword
  (SkipSubword (SkipSubword (TakeSubword Refl (SkipSubword (SkipSubword (TakeSubword Refl EndSubword)))))))))))))

private
0 pick0BA : NativeSubword pairBA [LBegin 0, LAdvance 0]
pick0BA = SkipSubword (SkipSubword (TakeSubword Refl (SkipSubword (SkipSubword (TakeSubword Refl EndSubword)))))

private
0 inReference : (n : Nat) -> NativeSubword pairBA (activationWord n (componentProgram r174ProvisionParent)) ->
  NativeSubword pairBA (activationWord (renameForward (currentNameBijection (endpointRenaming pairInputs)) n)
    (componentProgram r174ProvisionParent))
inReference n found = replace {p = \rho => NativeSubword pairBA (activationWord (renameForward rho n) (componentProgram r174ProvisionParent))}
  (sym pairEndpointNamesIdentity) found

||| The two actual supported spines authenticate the same numbered lifecycle
||| slots: Begin/Finish of 4 and Begin/Finish of 0 on both tapes.
public export
0 pairActivationRoster : PairedActivationRoster pairInputs
pairActivationRoster = MkPairedActivationRoster pairSupportCapital physical
  where
    0 physical : (n : Nat) -> Elem n (orderedSupportNames pairSupportCapital) -> PairedSupportedActivation pairInputs n
    physical n member = select
      (MkPairedSupportedActivation r174ProvisionParent pick4AB (inReference 4 pick4BA))
      (\only => select (MkPairedSupportedActivation r174ProvisionParent pick0AB (inReference 0 pick0BA))
        (\none => void (uninhabited none)) only) member
      where
        0 select : {head, actor : Nat} -> {tail : List Nat} -> PairedSupportedActivation pairInputs head ->
          (Elem actor tail -> PairedSupportedActivation pairInputs actor) ->
          Elem actor (head :: tail) -> PairedSupportedActivation pairInputs actor
        select first later Here = first
        select first later (There next) = later next

||| One roster of both native tapes, using their accepted registration tree,
||| same root projection and order-free generated controls, plus the two
||| explicitly located Activation subwords.
public export
0 pairSharedRoster : CommonGuardRoster pairInputs
pairSharedRoster = MkCommonGuardRoster
  (MkGuardInputRoster
    (o20AcceptedChronologyPairing pairNames pairAB pairBA
      (generatedGenerationBijection pairInputs) (generatedRegistrationTree pairInputs))
    (matchedRootProjection (sameExternalInputs pairInputs)) pairControls)
  pairActivationRoster

export
0 pairSharedBirths : rightChronology (retainedBirthChronologies (orchestrationSlots pairSharedRoster)) = pairRightBirths
pairSharedBirths = pairReferenceBirthScan

public export
pairReferenceControls : List (Bool, RegistrationGeneration Nat)
pairReferenceControls =
  [(False, MkRegistrationGeneration 1 3), (True, MkRegistrationGeneration 1 3),
   (False, MkRegistrationGeneration 5 11), (True, MkRegistrationGeneration 5 11)]

||| The scan depends on the actual current child generation at each control,
||| not on an assumed root/generated separation or an equality of positions.
export
0 pairSharedControls : l3r13ControlRoster pairNames 0 [] pairBA =
  [(4, False, MkRegistrationGeneration 1 3), (6, True, MkRegistrationGeneration 1 3),
   (12, False, MkRegistrationGeneration 5 11), (14, True, MkRegistrationGeneration 5 11)]
pairSharedControls = Refl

||| The explicit IDs used by the priority proof are exactly the authentic
||| roster's numbering, including support ranks and both birth ordinals.
export
0 pairSharedAlphabet : commonGuardSlots pairNames pairSharedRoster = pairNormalSlots
pairSharedAlphabet = rewrite pairSharedBirths in rewrite pairEndpointNamesIdentity in Refl
