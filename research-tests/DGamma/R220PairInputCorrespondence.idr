module DGamma.R220PairInputCorrespondence

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Core
import DGamma.Unified
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5O20ChronologyPairingSpike
import DGamma.Metatheory
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213ProvisionSource
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R220OrderFreeInputs
import DGamma.Section3Example
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 noUnloadAction : PairAction -> Bool
noUnloadAction (LUnload _) = False
noUnloadAction _ = True

0 noUnloadTape : {0 first, end : PairState} -> Transitions first end -> Bool
noUnloadTape NoTransitions = True
noUnloadTape (MoreTransitions edge rest) = noUnloadAction (transitionAction edge) && noUnloadTape rest

0 proveNoUnload : {0 first, end : PairState} -> (actor : Nat) -> (tape : Transitions first end) ->
  noUnloadTape tape = True -> NoParentUnload actor tape
proveNoUnload actor NoTransitions _ = NoParentUnloadEnd
proveNoUnload actor (MoreTransitions edge rest) safe =
  NoParentUnloadStep edge rest (\exact => notThis (fst (andBoth _ _ safe)) exact)
    (proveNoUnload actor rest (snd (andBoth _ _ safe)))
  where
    0 andBoth : (a, b : Bool) -> (a && b) = True -> (a = True, b = True)
    andBoth True b exact = (Refl, exact)
    andBoth False b exact = case exact of Refl impossible

    0 notThis : noUnloadAction (transitionAction edge) = True -> transitionAction edge = LUnload actor -> Void
    notThis yes exact = case trans (sym (cong noUnloadAction exact)) yes of Refl impossible

0 skipBothRegistration :
  {0 l0, l1, le, r0, r1, re : PairState} ->
  {0 leftHead : Transition l0 l1} -> {0 leftTail : Transitions l1 le} ->
  {0 rightHead : Transition r0 r1} -> {0 rightTail : Transitions r1 re} ->
  {0 lp, rp : Nat} -> {0 li, lf, ri, rf : RegistrationIndexState Nat} ->
  {0 pendingL, pendingR : List (RegistrationEvent Nat ToyKey ToyRuntime String ToyValue)} ->
  isGeneratedRegistrationAction (transitionAction leftHead) = False ->
  isGeneratedRegistrationAction (transitionAction rightHead) = False ->
  RegistrationTraceCorrespondence pairNames pairGenerations
    (S lp) (advanceRegistrationIndex @{pairNames} lp (transitionAction leftHead) li) leftTail lf
    (S rp) (advanceRegistrationIndex @{pairNames} rp (transitionAction rightHead) ri) rightTail rf
    pendingL pendingR ->
  RegistrationTraceCorrespondence pairNames pairGenerations
    lp li (MoreTransitions leftHead leftTail) lf rp ri (MoreTransitions rightHead rightTail) rf pendingL pendingR
skipBothRegistration {leftHead} {leftTail} {rightHead} {rightTail} left right later =
  SkipLeftNonRegistration _ leftHead leftTail Refl left
    (SkipRightNonRegistration _ rightHead rightTail Refl right later)

0 liveRoots : GenerationEnvironment Nat
liveRoots = [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1)]

0 beginAB4, beginAB0, beginBA4, beginBA0 : RegistrationActivation Nat
beginAB4 = MkRegistrationActivation (MkRegistrationGeneration 4 0) 2
beginAB0 = MkRegistrationActivation (MkRegistrationGeneration 0 1) 10
beginBA4 = MkRegistrationActivation (MkRegistrationGeneration 4 0) 10
beginBA0 = MkRegistrationActivation (MkRegistrationGeneration 0 1) 2

0 finalIndexAB, finalIndexBA : RegistrationIndexState Nat
finalIndexAB = MkRegistrationIndexState liveRoots [(4, beginAB4), (0, beginAB0)]
  [(beginAB4, 1), (beginAB0, 1)] []
finalIndexBA = MkRegistrationIndexState liveRoots [(0, beginBA0), (4, beginBA4)]
  [(beginBA0, 1), (beginBA4, 1)] []

||| The first child on each tape is kept pending for its own parent.
||| Both parent episodes remain open; the presence of explicit O-Remove
||| does not classify the child birth as closing.
0 pairTree : RegistrationCorrespondenceByGeneration pairNames pairGenerations pairAB pairBA
pairTree = MkRegistrationCorrespondenceByGeneration finalIndexAB finalIndexBA $
  skipBothRegistration Refl Refl $ -- root 4
  skipBothRegistration Refl Refl $ -- root 0
  skipBothRegistration Refl Refl $ -- begin the first block
  QueueLeftGeneratedRegistration _ _ Refl
    (MkSurvivingRegistration beginAB4 Refl (proveNoUnload 4 _ Refl)) $
  QueueRightGeneratedRegistration _ _ Refl
    (MkSurvivingRegistration beginBA0 Refl (proveNoUnload 0 _ Refl)) $
  skipBothRegistration Refl Refl $ -- retire the first child
  skipBothRegistration Refl Refl $ -- finish the first owner
  skipBothRegistration Refl Refl $ -- remove the first child
  skipBothRegistration Refl Refl $ -- forced root 6
  skipBothRegistration Refl Refl $ -- retire 6
  skipBothRegistration Refl Refl $ -- remove 6
  skipBothRegistration Refl Refl $ -- begin the second block
  MatchLeftWithPendingRight _ _ Refl
    (MkSurvivingRegistration beginAB0 Refl (proveNoUnload 0 _ Refl)) [] _ []
    (MkRegistrationEventMatch Refl beginAB0 beginBA0 Refl Refl Refl Refl Refl) $
  MatchRightWithPendingLeft _ _ Refl
    (MkSurvivingRegistration beginBA4 Refl (proveNoUnload 4 _ Refl)) [] _ []
    (MkRegistrationEventMatch Refl beginAB4 beginBA4 Refl Refl Refl Refl Refl) $
  skipBothRegistration Refl Refl $ -- retire the second child
  skipBothRegistration Refl Refl $ -- finish the second owner
  skipBothRegistration Refl Refl $ -- remove the second child
  skipBothRegistration Refl Refl $ -- forced root 2
  skipBothRegistration Refl Refl $ -- retire 2
  skipBothRegistration Refl Refl $ -- remove 2
  RegistrationCorrespondenceEnd

0 skipBothRoots :
  {0 l0, l1, le, r0, r1, re : PairState} ->
  {0 leftHead : Transition l0 l1} -> {0 leftTail : Transitions l1 le} ->
  {0 rightHead : Transition r0 r1} -> {0 rightTail : Transitions r1 re} ->
  {0 site : Nat} ->
  isExternalRootBirthAction (transitionAction leftHead) = False ->
  isExternalRootBirthAction (transitionAction rightHead) = False ->
  ExternalRootBirthCorrespondence pairGenerations (S site) leftTail (S site) rightTail ->
  ExternalRootBirthCorrespondence pairGenerations
    site (MoreTransitions leftHead leftTail) site (MoreTransitions rightHead rightTail)
skipBothRoots {leftHead} {leftTail} {rightHead} {rightTail} left right later =
  SkipLeftNonExternalRootBirth _ leftHead leftTail Refl left
    (SkipRightNonExternalRootBirth _ rightHead rightTail Refl right later)

0 pairRootBirths : ExternalRootBirthCorrespondence pairGenerations 0 pairAB 0 pairBA
pairRootBirths =
  MatchExternalRootBirth _ _ _ _ Refl Refl Refl $ -- root 4
  MatchExternalRootBirth _ _ _ _ Refl Refl Refl $ -- root 0
  skipBothRoots Refl Refl $ -- begin, child birth/retire, finish, child remove
  skipBothRoots Refl Refl $
  skipBothRoots Refl Refl $
  skipBothRoots Refl Refl $
  skipBothRoots Refl Refl $
  MatchExternalRootBirth _ _ _ _ Refl Refl Refl $ -- forced root 6
  skipBothRoots Refl Refl $ -- retire/remove 6; begin the next block
  skipBothRoots Refl Refl $
  skipBothRoots Refl Refl $
  skipBothRoots Refl Refl $ -- child birth/retire, finish, child remove
  skipBothRoots Refl Refl $
  skipBothRoots Refl Refl $
  skipBothRoots Refl Refl $
  MatchExternalRootBirth _ _ _ _ Refl Refl Refl $ -- forced root 2
  skipBothRoots Refl Refl $ -- retire/remove 2
  skipBothRoots Refl Refl $
  ExternalRootBirthCorrespondenceEnd

0 lookupFixed : (n : Nat) -> (0 live : GenerationEnvironment Nat) ->
  (stamp : RegistrationGeneration Nat) ->
  All (\entry => generationForward pairGenerations (snd entry) = snd entry) live ->
  lookupCurrentGeneration @{pairNames} n live = Just stamp ->
  generationForward pairGenerations stamp = stamp
lookupFixed n [] stamp [] Refl impossible
lookupFixed n ((actor, generation) :: live) stamp (fixed :: later) current with (decEq @{pairNames} n actor)
  lookupFixed n ((n, generation) :: live) stamp (fixed :: later) current | Yes Refl =
    replace {p = \selected => generationForward pairGenerations selected = selected} (justInjective current) fixed
  lookupFixed n ((actor, generation) :: live) stamp (fixed :: later) current | No different =
    lookupFixed n live stamp later current

0 pairEndpointNames : CurrentEndpointRenaming pairNames pairKeys pairGenerations pairAB pairBA pairTree
pairEndpointNames = MkCurrentEndpointRenaming identityNameBijection
  (\_, _, _, _ => Refl) (\_, _, _, _ => Refl)
  (\n, stamp, current => Right (stamp ** (lookupFixed n liveRoots stamp [Refl, Refl] current, current)))
  (\n, stamp, current => Right (stamp ** (lookupFixed n liveRoots stamp [Refl, Refl] current, current)))

||| Use the literal external inputs (including both forced roots), and
||| compare generated registrations at their respective parent-local slots.
public export
0 pairInputs : SameOrchestrationModuloGenerated pairNames pairKeys pairAB pairBA
pairInputs = MkSameOrchestrationModuloGenerated pairGenerations r220LiteralSameInputs
  pairRootBirths pairTree pairEndpointNames

public export
PairBirth : Type
PairBirth = RegistrationEvent Nat ToyKey ToyRuntime String ToyValue

||| The concrete reference births are the retained ones in the original
||| native BA scan. Neither later explicit removal ends its parent's episode.
public export
pairRightBirths : List PairBirth
pairRightBirths =
  [ MkRegistrationEvent 1 0 providerComponent (MkRegistrationGeneration 1 3)
      (Just (MkRegistrationActivation (MkRegistrationGeneration 0 1) 2)) 0
  , MkRegistrationEvent 5 4 providerComponent (MkRegistrationGeneration 5 11)
      (Just (MkRegistrationActivation (MkRegistrationGeneration 4 0) 10)) 0
  ]

export
0 pairReferenceBirthScan : rightChronology (o20AcceptedChronologyPairing pairNames pairAB pairBA
  (generatedGenerationBijection pairInputs) (generatedRegistrationTree pairInputs)) = pairRightBirths
pairReferenceBirthScan = Refl

export
0 pairEndpointNamesIdentity : currentNameBijection (endpointRenaming pairInputs) = identityNameBijection
pairEndpointNamesIdentity = Refl

||| R214's own retained history, before reading any R220 roster.
export
0 pairABBirthScan : leftChronology (o20AcceptedChronologyPairing pairNames pairAB pairBA
  (generatedGenerationBijection pairInputs) (generatedRegistrationTree pairInputs)) =
  [ MkRegistrationEvent 5 4 providerComponent (MkRegistrationGeneration 5 3)
      (Just (MkRegistrationActivation (MkRegistrationGeneration 4 0) 2)) 0
  , MkRegistrationEvent 1 0 providerComponent (MkRegistrationGeneration 1 11)
      (Just (MkRegistrationActivation (MkRegistrationGeneration 0 1) 10)) 0
  ]
pairABBirthScan = Refl

||| The actual current-name map keeps the two literal registrar names and
||| acts as identity on every other name in the exact observation too.
export
0 pairEndpointNamesLiteral : (n : Nat) -> renameForward (currentNameBijection (endpointRenaming pairInputs)) n = n
pairEndpointNamesLiteral _ = Refl

||| Both AB registrations are retained activations, even though their
||| children were explicitly removed. The closing classification is empty.
export
0 pairABDeletedEmpty : indexedDeletedGenerations (leftFinalIndex (generatedRegistrationTree pairInputs)) = []
pairABDeletedEmpty = Refl
