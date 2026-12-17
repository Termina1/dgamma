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
import DGamma.CP5L3R65ActiveRow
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

private
0 exactActiveRow : (end : PairState) -> (n : Nat) ->
  lookupFiber @{pairNames} n (registry end) = Just
    (setFiberRuntime (freshFiber r174ProvisionParent Root)
      (restrictOwnedPreservingOrder @{pairKeys} toyEmptySpec emptyContext)
      (Active (pushLocalUndo @{pairKeys} toyEmptySpec id id) EmptyView)) ->
  (row : L3R65ActiveRow pairNames end n ** activeComponent row = r174ProvisionParent)
exactActiveRow end n found =
  (MkL3R65ActiveRow r174ProvisionParent Root False
    (restrictOwnedPreservingOrder @{pairKeys} toyEmptySpec emptyContext)
    (pushLocalUndo @{pairKeys} toyEmptySpec id id) EmptyView found ** Refl)

private
0 pairActualActivation : (n : Nat) -> NativeSubword pairAB (activationWord n (componentProgram r174ProvisionParent)) ->
  NativeSubword pairBA (activationWord n (componentProgram r174ProvisionParent)) ->
  (row : L3R65ActiveRow pairNames (r213PairCut 18) n ** activeComponent row = r174ProvisionParent) ->
  (row : L3R65ActiveRow pairNames (fst r220BAPlan) n ** activeComponent row = r174ProvisionParent) ->
  PairedSupportedActivation pairInputs n
pairActualActivation n left right source peer = MkPairedSupportedActivation r174ProvisionParent left (inReference n right)
  (fst source) (fst target) (snd source) (snd target)
  where
    0 target : (row : L3R65ActiveRow pairNames (fst r220BAPlan) (renameForward (currentNameBijection (endpointRenaming pairInputs)) n) **
      activeComponent row = r174ProvisionParent)
    target = replace {p = \actor => (row : L3R65ActiveRow pairNames (fst r220BAPlan) actor ** activeComponent row = r174ProvisionParent)}
      (cong (\rho => renameForward rho n) (sym pairEndpointNamesIdentity)) peer

||| The two actual supported spines authenticate the same numbered lifecycle
||| slots: Begin/Finish of 4 and Begin/Finish of 0 on both tapes.
public export
0 pairActivationRoster : PairedActivationRoster pairInputs
pairActivationRoster = MkPairedActivationRoster pairSupportCapital physical
  where
    0 physical : (n : Nat) -> Elem n (orderedSupportNames pairSupportCapital) -> PairedSupportedActivation pairInputs n
    physical n member = select
      (pairActualActivation 4 pick4AB pick4BA (exactActiveRow (r213PairCut 18) 4 Refl) (exactActiveRow (fst r220BAPlan) 4 Refl))
      (\only => select
        (pairActualActivation 0 pick0AB pick0BA (exactActiveRow (r213PairCut 18) 0 Refl) (exactActiveRow (fst r220BAPlan) 0 Refl))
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
private
pairRawControls : List (Nat, Bool, RegistrationGeneration Nat)
pairRawControls =
  [(4, False, MkRegistrationGeneration 1 3), (6, True, MkRegistrationGeneration 1 3),
   (12, False, MkRegistrationGeneration 5 11), (14, True, MkRegistrationGeneration 5 11)]

export
0 pairSharedControls : l3r13ControlRoster pairNames 0 [] pairBA = pairRawControls
pairSharedControls = Refl

private
0 layout : {start, endL, endR : PairState} ->
  {0 left : Transitions start endL} -> {0 right : Transitions start endR} ->
  {inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right} ->
  (roster : CommonGuardRoster inputs) -> List PairSlot
layout {right} {inputs} roster =
  map (MkGuardSlot RootInputSlot 0) (rootProjection pairNames right) ++
  map (controlEntry pairNames born referenceSupport)
    (referenceControlRows (retainedControlWord pairNames (birthStamps born) id (l3r13ControlRoster pairNames 0 [] right))) ++
  map (birthEntry pairNames referenceSupport) born ++
  collectActivations support (rosterActivation (lifecycleSlots roster)) 0
  where
    0 born : List PairBirth
    born = rightChronology (retainedBirthChronologies (orchestrationSlots roster))

    0 support : List Nat
    support = orderedSupportNames (rosterSupportOrder (lifecycleSlots roster))

    0 referenceSupport : List Nat
    referenceSupport = map (renameForward (currentNameBijection (endpointRenaming inputs))) support

private
0 rosterLayout : {start, endL, endR : PairState} ->
  {0 left : Transitions start endL} -> {0 right : Transitions start endR} ->
  {inputs : SameOrchestrationModuloGenerated pairNames pairKeys left right} ->
  (roster : CommonGuardRoster inputs) -> commonGuardSlots pairNames roster = layout roster
rosterLayout (MkCommonGuardRoster _ _) = Refl

private
pairActivationPart : List PairSlot
pairActivationPart = [MkGuardSlot (ActivationSlot 0) 1 (LBegin 4), MkGuardSlot (ActivationSlot 0) 1 (LAdvance 4),
  MkGuardSlot (ActivationSlot 1) 2 (LBegin 0), MkGuardSlot (ActivationSlot 1) 2 (LAdvance 0)]

private
0 pairActivationLayout : collectActivations [4, 0] (rosterActivation pairActivationRoster) 0 = pairActivationPart
pairActivationLayout = rewrite pairEndpointNamesIdentity in Refl

||| Instantiate the finite layout only after abstracting the physical
||| scans. No equality substitution unfolds the dependent original tapes.
private
0 instantiatedLayout : (roots : List PairAction) -> (born : List PairBirth) -> (reference : List Nat) ->
  (controls : List (Nat, Bool, RegistrationGeneration Nat)) -> (activations : List PairSlot) ->
  roots = map slotAction (take 8 pairNormalSlots) -> born = pairRightBirths -> reference = [4,0] ->
  controls = pairRawControls -> activations = pairActivationPart ->
  map (MkGuardSlot RootInputSlot 0) roots ++
    map (controlEntry pairNames born reference) (referenceControlRows (retainedControlWord pairNames (birthStamps born) id controls)) ++
    map (birthEntry pairNames reference) born ++ activations = pairNormalSlots
instantiatedLayout _ _ _ _ _ Refl Refl Refl Refl Refl = Refl

||| The explicit IDs used by the priority proof are exactly the authentic
||| roster's numbering, including support ranks and both birth ordinals.
export
0 pairSharedAlphabet : commonGuardSlots pairNames pairSharedRoster = pairNormalSlots
pairSharedAlphabet = trans (rosterLayout pairSharedRoster)
  (instantiatedLayout (rootProjection pairNames pairBA) (rightChronology (retainedBirthChronologies (orchestrationSlots pairSharedRoster)))
    (map (renameForward (currentNameBijection (endpointRenaming pairInputs))) [4,0])
    (l3r13ControlRoster pairNames 0 [] pairBA) (collectActivations [4,0] (rosterActivation pairActivationRoster) 0)
    Refl pairSharedBirths (rewrite pairEndpointNamesIdentity in Refl) pairSharedControls pairActivationLayout)
