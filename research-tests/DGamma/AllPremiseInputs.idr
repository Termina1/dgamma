module DGamma.AllPremiseInputs

import DGamma.AllPremiseTape
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R13AssemblePhysicalA9
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRowTransport
import Data.Maybe
import DGamma.CP5L3R13UseObservedControlRows
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

export
0 skipNone : {before, after : W} -> (edge : Transition before after) ->
  isLifecycleAction (transitionAction edge) = True -> RootOrchestrationStep names edge -> Void
skipNone edge live (RootInsertStep label) = absurd (trans (sym (cong isLifecycleAction label)) live)
skipNone edge live (RootRetireStep _ _ _ label) = absurd (trans (sym (cong isLifecycleAction label)) live)
skipNone edge live (RootRemoveStep _ _ _ label) = absurd (trans (sym (cong isLifecycleAction label)) live)

0 skipBirth : RootOrchestrationStep names edge8 -> Void
skipBirth (RootInsertStep Refl) impossible
skipBirth (RootRetireStep _ _ _ Refl) impossible
skipBirth (RootRemoveStep _ _ _ Refl) impossible

0 skipChildRetirement : RootOrchestrationStep names edge10 -> Void
skipChildRetirement (RootInsertStep Refl) impossible
skipChildRetirement (RootRetireStep _ Refl Refl Refl) impossible
skipChildRetirement (RootRemoveStep _ _ _ Refl) impossible

0 common19 : Transitions cut19 cut19
common19 = NoTransitions

0 common18 : Transitions cut18 cut19
common18 = MoreTransitions edge18 common19

0 common17 : Transitions cut17 cut19
common17 = MoreTransitions edge17 common18

0 common16 : Transitions cut16 cut19
common16 = MoreTransitions edge16 common17

0 left15 : Transitions cut15 cut19
left15 = MoreTransitions edge15 common16

0 right15 : Transitions otherCut15 cut19
right15 = MoreTransitions otherEdge15 common16

0 left14 : Transitions cut14 cut19
left14 = MoreTransitions edge14 left15

0 right14 : Transitions cut14 cut19
right14 = MoreTransitions otherEdge14 right15

0 left13 : Transitions cut13 cut19
left13 = MoreTransitions edge13 left14

0 right13 : Transitions cut13 cut19
right13 = MoreTransitions edge13 right14

0 left12 : Transitions cut12 cut19
left12 = MoreTransitions edge12 left13

0 right12 : Transitions cut12 cut19
right12 = MoreTransitions edge12 right13

0 left11 : Transitions cut11 cut19
left11 = MoreTransitions edge11 left12

0 right11 : Transitions cut11 cut19
right11 = MoreTransitions edge11 right12

0 left10 : Transitions cut10 cut19
left10 = MoreTransitions edge10 left11

0 right10 : Transitions cut10 cut19
right10 = MoreTransitions edge10 right11

0 left9 : Transitions cut9 cut19
left9 = MoreTransitions edge9 left10

0 right9 : Transitions cut9 cut19
right9 = MoreTransitions edge9 right10

0 left8 : Transitions cut8 cut19
left8 = MoreTransitions edge8 left9

0 right8 : Transitions cut8 cut19
right8 = MoreTransitions edge8 right9

0 left7 : Transitions cut7 cut19
left7 = MoreTransitions edge7 left8

0 right7 : Transitions cut7 cut19
right7 = MoreTransitions edge7 right8

0 left6 : Transitions cut6 cut19
left6 = MoreTransitions edge6 left7

0 right6 : Transitions cut6 cut19
right6 = MoreTransitions edge6 right7

0 left5 : Transitions cut5 cut19
left5 = MoreTransitions edge5 left6

0 right5 : Transitions cut5 cut19
right5 = MoreTransitions edge5 right6

0 left4 : Transitions cut4 cut19
left4 = MoreTransitions edge4 left5

0 right4 : Transitions cut4 cut19
right4 = MoreTransitions edge4 right5

0 left3 : Transitions cut3 cut19
left3 = MoreTransitions edge3 left4

0 right3 : Transitions cut3 cut19
right3 = MoreTransitions edge3 right4

0 left2 : Transitions cut2 cut19
left2 = MoreTransitions edge2 left3

0 right2 : Transitions cut2 cut19
right2 = MoreTransitions edge2 right3

0 left1 : Transitions cut1 cut19
left1 = MoreTransitions edge1 left2

0 right1 : Transitions cut1 cut19
right1 = MoreTransitions edge1 right2

0 left0 : Transitions cut0 cut19
left0 = MoreTransitions edge0 left1

0 right0 : Transitions cut0 cut19
right0 = MoreTransitions edge0 right1

0 external : SameExternalOrchestration names leftTape rightTape
external =
  MatchExternalInput (OInsert 0 Root provider) edge0 left1 (RootInsertStep Refl) edge0 right1 (RootInsertStep Refl) Refl Refl $
  MatchExternalInput (OInsert 1 Root consumer) edge1 left2 (RootInsertStep Refl) edge1 right2 (RootInsertStep Refl) Refl Refl $
  MatchExternalInput (OInsert 2 Root registrar) edge2 left3 (RootInsertStep Refl) edge2 right3 (RootInsertStep Refl) Refl Refl $
  SkipLeftInternal edge3 left4 (skipNone edge3 Refl) $
  SkipRightInternal edge3 right4 (skipNone edge3 Refl) $
  SkipLeftInternal edge4 left5 (skipNone edge4 Refl) $
  SkipRightInternal edge4 right5 (skipNone edge4 Refl) $
  SkipLeftInternal edge5 left6 (skipNone edge5 Refl) $
  SkipRightInternal edge5 right6 (skipNone edge5 Refl) $
  SkipLeftInternal edge6 left7 (skipNone edge6 Refl) $
  SkipRightInternal edge6 right7 (skipNone edge6 Refl) $
  SkipLeftInternal edge7 left8 (skipNone edge7 Refl) $
  SkipRightInternal edge7 right8 (skipNone edge7 Refl) $
  SkipLeftInternal edge8 left9 skipBirth $
  SkipRightInternal edge8 right9 skipBirth $
  SkipLeftInternal edge9 left10 (skipNone edge9 Refl) $
  SkipRightInternal edge9 right10 (skipNone edge9 Refl) $
  SkipLeftInternal edge10 left11 skipChildRetirement $
  SkipRightInternal edge10 right11 skipChildRetirement $
  MatchExternalInput (ORetire 0) edge11 left12 (RootRetireStep pActive Refl Refl Refl) edge11 right12 (RootRetireStep pActive Refl Refl Refl) Refl Refl $
  MatchExternalInput (ORetire 2) edge12 left13 (RootRetireStep rActive Refl Refl Refl) edge12 right13 (RootRetireStep rActive Refl Refl Refl) Refl Refl $
  SkipLeftInternal edge13 left14 (skipNone edge13 Refl) $
  SkipRightInternal edge13 right14 (skipNone edge13 Refl) $
  SkipLeftInternal edge14 left15 (skipNone edge14 Refl) $
  SkipRightInternal otherEdge14 right15 (skipNone otherEdge14 Refl) $
  SkipLeftInternal edge15 common16 (skipNone edge15 Refl) $
  SkipRightInternal otherEdge15 common16 (skipNone otherEdge15 Refl) $
  SkipLeftInternal edge16 common17 (skipNone edge16 Refl) $
  SkipRightInternal edge16 common17 (skipNone edge16 Refl) $
  SkipLeftInternal edge17 common18 (skipNone edge17 Refl) $
  SkipRightInternal edge17 common18 (skipNone edge17 Refl) $
  SkipLeftInternal edge18 common19 (skipNone edge18 Refl) $
  SkipRightInternal edge18 common19 (skipNone edge18 Refl) $
  SameExternalOrchestrationEnd

identityGeneration : RegistrationGenerationBijection Nat
identityGeneration = identityRegistrationGenerationBijection

0 rootBirths : ExternalRootBirthCorrespondence identityGeneration 0 leftTape 0 rightTape
rootBirths =
  MatchExternalRootBirth edge0 left1 edge0 right1 Refl Refl Refl $
  MatchExternalRootBirth edge1 left2 edge1 right2 Refl Refl Refl $
  MatchExternalRootBirth edge2 left3 edge2 right3 Refl Refl Refl $
  SkipLeftNonExternalRootBirth (LBegin 0) edge3 left4 Refl Refl $
  SkipRightNonExternalRootBirth (LBegin 0) edge3 right4 Refl Refl $
  SkipLeftNonExternalRootBirth (LAdvance 0) edge4 left5 Refl Refl $
  SkipRightNonExternalRootBirth (LAdvance 0) edge4 right5 Refl Refl $
  SkipLeftNonExternalRootBirth (LBegin 1) edge5 left6 Refl Refl $
  SkipRightNonExternalRootBirth (LBegin 1) edge5 right6 Refl Refl $
  SkipLeftNonExternalRootBirth (LAdvance 1) edge6 left7 Refl Refl $
  SkipRightNonExternalRootBirth (LAdvance 1) edge6 right7 Refl Refl $
  SkipLeftNonExternalRootBirth (LBegin 2) edge7 left8 Refl Refl $
  SkipRightNonExternalRootBirth (LBegin 2) edge7 right8 Refl Refl $
  SkipLeftNonExternalRootBirth (OInsert 3 (ChildOf 2) child) edge8 left9 Refl Refl $
  SkipRightNonExternalRootBirth (OInsert 3 (ChildOf 2) child) edge8 right9 Refl Refl $
  SkipLeftNonExternalRootBirth (LAdvance 2) edge9 left10 Refl Refl $
  SkipRightNonExternalRootBirth (LAdvance 2) edge9 right10 Refl Refl $
  SkipLeftNonExternalRootBirth (ORetire 3) edge10 left11 Refl Refl $
  SkipRightNonExternalRootBirth (ORetire 3) edge10 right11 Refl Refl $
  SkipLeftNonExternalRootBirth (ORetire 0) edge11 left12 Refl Refl $
  SkipRightNonExternalRootBirth (ORetire 0) edge11 right12 Refl Refl $
  SkipLeftNonExternalRootBirth (ORetire 2) edge12 left13 Refl Refl $
  SkipRightNonExternalRootBirth (ORetire 2) edge12 right13 Refl Refl $
  SkipLeftNonExternalRootBirth (LLeave 0) edge13 left14 Refl Refl $
  SkipRightNonExternalRootBirth (LLeave 0) edge13 right14 Refl Refl $
  SkipLeftNonExternalRootBirth (LLeave 1) edge14 left15 Refl Refl $
  SkipRightNonExternalRootBirth (LLeave 2) otherEdge14 right15 Refl Refl $
  SkipLeftNonExternalRootBirth (LLeave 2) edge15 common16 Refl Refl $
  SkipRightNonExternalRootBirth (LLeave 1) otherEdge15 common16 Refl Refl $
  SkipLeftNonExternalRootBirth (LUnload 2) edge16 common17 Refl Refl $
  SkipRightNonExternalRootBirth (LUnload 2) edge16 common17 Refl Refl $
  SkipLeftNonExternalRootBirth (LUnload 1) edge17 common18 Refl Refl $
  SkipRightNonExternalRootBirth (LUnload 1) edge17 common18 Refl Refl $
  SkipLeftNonExternalRootBirth (LUnload 0) edge18 common19 Refl Refl $
  SkipRightNonExternalRootBirth (LUnload 0) edge18 common19 Refl Refl $
  ExternalRootBirthCorrespondenceEnd

registrationEnd : RegistrationIndexState Nat
registrationEnd = MkRegistrationIndexState
  [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 1),
   (2, MkRegistrationGeneration 2 2), (3, MkRegistrationGeneration 3 8)]
  [] [] [MkRegistrationGeneration 3 8]

beforeBirth : RegistrationIndexState Nat
beforeBirth = MkRegistrationIndexState
  [(0, MkRegistrationGeneration 0 0), (1, MkRegistrationGeneration 1 1), (2, MkRegistrationGeneration 2 2)]
  [(0, MkRegistrationActivation (MkRegistrationGeneration 0 0) 3),
   (1, MkRegistrationActivation (MkRegistrationGeneration 1 1) 5),
   (2, MkRegistrationActivation (MkRegistrationGeneration 2 2) 7)] [] []

0 discard : {first, last : W} -> {tail : Transitions first last} ->
  ActionOccurs (LUnload 2) tail ->
  DeletedClosingRegistration (registrationEventAt @{names} 8 beforeBirth 3 2 child) tail
discard unload = MkDeletedClosingRegistration (MkRegistrationActivation (MkRegistrationGeneration 2 2) 7) Refl unload

0 registrationSpine : RegistrationTraceCorrespondence names identityGeneration
  0 emptyRegistrationIndex leftTape registrationEnd 0 emptyRegistrationIndex rightTape registrationEnd [] []
registrationSpine =
  SkipLeftNonRegistration (OInsert 0 Root provider) edge0 left1 Refl Refl $
  SkipRightNonRegistration (OInsert 0 Root provider) edge0 right1 Refl Refl $
  SkipLeftNonRegistration (OInsert 1 Root consumer) edge1 left2 Refl Refl $
  SkipRightNonRegistration (OInsert 1 Root consumer) edge1 right2 Refl Refl $
  SkipLeftNonRegistration (OInsert 2 Root registrar) edge2 left3 Refl Refl $
  SkipRightNonRegistration (OInsert 2 Root registrar) edge2 right3 Refl Refl $
  SkipLeftNonRegistration (LBegin 0) edge3 left4 Refl Refl $
  SkipRightNonRegistration (LBegin 0) edge3 right4 Refl Refl $
  SkipLeftNonRegistration (LAdvance 0) edge4 left5 Refl Refl $
  SkipRightNonRegistration (LAdvance 0) edge4 right5 Refl Refl $
  SkipLeftNonRegistration (LBegin 1) edge5 left6 Refl Refl $
  SkipRightNonRegistration (LBegin 1) edge5 right6 Refl Refl $
  SkipLeftNonRegistration (LAdvance 1) edge6 left7 Refl Refl $
  SkipRightNonRegistration (LAdvance 1) edge6 right7 Refl Refl $
  SkipLeftNonRegistration (LBegin 2) edge7 left8 Refl Refl $
  SkipRightNonRegistration (LBegin 2) edge7 right8 Refl Refl $
  DiscardLeftDeletedRegistration edge8 left9 Refl (discard (ActionOccursLater edge9 left10 $ ActionOccursLater edge10 left11 $ ActionOccursLater edge11 left12 $ ActionOccursLater edge12 left13 $ ActionOccursLater edge13 left14 $ ActionOccursLater edge14 left15 $ ActionOccursLater edge15 common16 $ ActionOccursHere edge16 common17 Refl)) $
  DiscardRightDeletedRegistration edge8 right9 Refl (discard (ActionOccursLater edge9 right10 $ ActionOccursLater edge10 right11 $ ActionOccursLater edge11 right12 $ ActionOccursLater edge12 right13 $ ActionOccursLater edge13 right14 $ ActionOccursLater otherEdge14 right15 $ ActionOccursLater otherEdge15 common16 $ ActionOccursHere edge16 common17 Refl)) $
  SkipLeftNonRegistration (LAdvance 2) edge9 left10 Refl Refl $
  SkipRightNonRegistration (LAdvance 2) edge9 right10 Refl Refl $
  SkipLeftNonRegistration (ORetire 3) edge10 left11 Refl Refl $
  SkipRightNonRegistration (ORetire 3) edge10 right11 Refl Refl $
  SkipLeftNonRegistration (ORetire 0) edge11 left12 Refl Refl $
  SkipRightNonRegistration (ORetire 0) edge11 right12 Refl Refl $
  SkipLeftNonRegistration (ORetire 2) edge12 left13 Refl Refl $
  SkipRightNonRegistration (ORetire 2) edge12 right13 Refl Refl $
  SkipLeftNonRegistration (LLeave 0) edge13 left14 Refl Refl $
  SkipRightNonRegistration (LLeave 0) edge13 right14 Refl Refl $
  SkipLeftNonRegistration (LLeave 1) edge14 left15 Refl Refl $
  SkipRightNonRegistration (LLeave 2) otherEdge14 right15 Refl Refl $
  SkipLeftNonRegistration (LLeave 2) edge15 common16 Refl Refl $
  SkipRightNonRegistration (LLeave 1) otherEdge15 common16 Refl Refl $
  SkipLeftNonRegistration (LUnload 2) edge16 common17 Refl Refl $
  SkipRightNonRegistration (LUnload 2) edge16 common17 Refl Refl $
  SkipLeftNonRegistration (LUnload 1) edge17 common18 Refl Refl $
  SkipRightNonRegistration (LUnload 1) edge17 common18 Refl Refl $
  SkipLeftNonRegistration (LUnload 0) edge18 common19 Refl Refl $
  SkipRightNonRegistration (LUnload 0) edge18 common19 Refl Refl $
  RegistrationCorrespondenceEnd

0 registrations : RegistrationCorrespondenceByGeneration names identityGeneration leftTape rightTape
registrations = MkRegistrationCorrespondenceByGeneration registrationEnd registrationEnd registrationSpine

export
0 scheduleInputs : SameOrchestrationModuloGenerated names keys leftTape rightTape
scheduleInputs = MkSameOrchestrationModuloGenerated identityGeneration external rootBirths registrations
  (MkCurrentEndpointRenaming identityNameBijection
    (\_, _, _, _ => Refl) (\_, _, _, _ => Refl)
    (\_, birth, current => Right (birth ** (Refl, current)))
    (\_, birth, current => Right (birth ** (Refl, current))))

||| The discarded child remains physically present and inert at both actual
||| endpoints. Its retirement is paired by the exact generation, not ignored.
controlRoster : List (Nat, Bool, RegistrationGeneration Nat)
controlRoster = [(10, False, MkRegistrationGeneration 3 8)]

0 leftControls : l3r13ControlRoster names 0 [] leftTape = controlRoster
leftControls = Refl

0 rightControls : l3r13ControlRoster names 0 [] rightTape = controlRoster
rightControls = Refl

export
0 scheduleA9 : GeneratedOrchestrationPaired Nat () () Void (const ()) names leftTape rightTape
  (generatedGenerationBijection scheduleInputs)
scheduleA9 = generatedOrchestrationForgetOrder
  (l3r13AssemblePhysicalA9 names leftTape rightTape identityGeneration
    (l3r13UseObservedControlRows {stampMap = id} leftControls rightControls (\(pos, remove, birth), member => member))
    (l3r13UseObservedControlRows {stampMap = id} rightControls leftControls (\(pos, remove, birth), member => member)))

birthOrdinal : Nat -> Nat
birthOrdinal 3 = 8
birthOrdinal n = n

0 uniqueFromBirthSites : (tape : Transitions cut0 cut19) ->
  ((ordinal, n : Nat) -> rawInsertionNameAt Nat () () Void (const ()) ordinal tape = Just n -> birthOrdinal n = ordinal) ->
  UniqueRawNameInsertions Nat () () Void (const ()) names keys tape
uniqueFromBirthSites tape observed = MkUniqueRawNameInsertions
  (\n, lp, rp, lc, rc, l, r =>
    trans (sym (observed (locatedActionOrdinal l) n (rawInsertionNameAtLocated Nat () () Void (const ()) tape n lp lc l)))
      (observed (locatedActionOrdinal r) n (rawInsertionNameAtLocated Nat () () Void (const ()) tape n rp rc r)))

0 leftBirthSites : (ordinal, n : Nat) ->
  rawInsertionNameAt Nat () () Void (const ()) ordinal leftTape = Just n -> birthOrdinal n = ordinal
leftBirthSites 0 _ Refl = Refl
leftBirthSites 1 _ Refl = Refl
leftBirthSites 2 _ Refl = Refl
leftBirthSites 3 _ Refl impossible
leftBirthSites 4 _ Refl impossible
leftBirthSites 5 _ Refl impossible
leftBirthSites 6 _ Refl impossible
leftBirthSites 7 _ Refl impossible
leftBirthSites 8 _ Refl = Refl
leftBirthSites 9 _ Refl impossible
leftBirthSites 10 _ Refl impossible
leftBirthSites 11 _ Refl impossible
leftBirthSites 12 _ Refl impossible
leftBirthSites 13 _ Refl impossible
leftBirthSites 14 _ Refl impossible
leftBirthSites 15 _ Refl impossible
leftBirthSites 16 _ Refl impossible
leftBirthSites 17 _ Refl impossible
leftBirthSites 18 _ Refl impossible
leftBirthSites (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S _))))))))))))))))))) _ Refl impossible

export
0 leftUnique : UniqueRawNameInsertions Nat () () Void (const ()) names keys leftTape
leftUnique = uniqueFromBirthSites leftTape leftBirthSites

0 rightBirthSites : (ordinal, n : Nat) ->
  rawInsertionNameAt Nat () () Void (const ()) ordinal rightTape = Just n -> birthOrdinal n = ordinal
rightBirthSites 0 _ Refl = Refl
rightBirthSites 1 _ Refl = Refl
rightBirthSites 2 _ Refl = Refl
rightBirthSites 3 _ Refl impossible
rightBirthSites 4 _ Refl impossible
rightBirthSites 5 _ Refl impossible
rightBirthSites 6 _ Refl impossible
rightBirthSites 7 _ Refl impossible
rightBirthSites 8 _ Refl = Refl
rightBirthSites 9 _ Refl impossible
rightBirthSites 10 _ Refl impossible
rightBirthSites 11 _ Refl impossible
rightBirthSites 12 _ Refl impossible
rightBirthSites 13 _ Refl impossible
rightBirthSites 14 _ Refl impossible
rightBirthSites 15 _ Refl impossible
rightBirthSites 16 _ Refl impossible
rightBirthSites 17 _ Refl impossible
rightBirthSites 18 _ Refl impossible
rightBirthSites (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S _))))))))))))))))))) _ Refl impossible

export
0 rightUnique : UniqueRawNameInsertions Nat () () Void (const ()) names keys rightTape
rightUnique = uniqueFromBirthSites rightTape rightBirthSites

||| This is the actual Lemma-57 case at the endpoint, not just a witness that
||| some historical O-Insert was discarded: J is still resident, retired,
||| childless, cleanly inactive, and unsupported.
export
0 leftChildVestigial : VestigialEndpointGeneration Nat () () Void (const ()) names keys
  (leftFinalGenerations (generatedRegistrationTree scheduleInputs))
  (leftDeletedGenerations (generatedRegistrationTree scheduleInputs)) 3 cut19
leftChildVestigial = MkVestigialEndpointGeneration (MkRegistrationGeneration 3 8)
  Refl Here jRet Refl Refl Refl Refl Refl Refl

export
0 rightChildVestigial : VestigialEndpointGeneration Nat () () Void (const ()) names keys
  (rightFinalGenerations (generatedRegistrationTree scheduleInputs))
  (rightDeletedGenerations (generatedRegistrationTree scheduleInputs)) 3 cut19
rightChildVestigial = MkVestigialEndpointGeneration (MkRegistrationGeneration 3 8)
  Refl Here jRet Refl Refl Refl Refl Refl Refl

export
0 leftInversion : ActionBefore (LLeave 1) (LLeave 2) leftTape
leftInversion =
  ActionBeforeLater edge0 left1 $
  ActionBeforeLater edge1 left2 $
  ActionBeforeLater edge2 left3 $
  ActionBeforeLater edge3 left4 $
  ActionBeforeLater edge4 left5 $
  ActionBeforeLater edge5 left6 $
  ActionBeforeLater edge6 left7 $
  ActionBeforeLater edge7 left8 $
  ActionBeforeLater edge8 left9 $
  ActionBeforeLater edge9 left10 $
  ActionBeforeLater edge10 left11 $
  ActionBeforeLater edge11 left12 $
  ActionBeforeLater edge12 left13 $
  ActionBeforeLater edge13 left14 $
  ActionBeforeHere edge14 left15 Refl (ActionOccursHere edge15 common16 Refl)

export
0 rightInversion : ActionBefore (LLeave 2) (LLeave 1) rightTape
rightInversion =
  ActionBeforeLater edge0 right1 $
  ActionBeforeLater edge1 right2 $
  ActionBeforeLater edge2 right3 $
  ActionBeforeLater edge3 right4 $
  ActionBeforeLater edge4 right5 $
  ActionBeforeLater edge5 right6 $
  ActionBeforeLater edge6 right7 $
  ActionBeforeLater edge7 right8 $
  ActionBeforeLater edge8 right9 $
  ActionBeforeLater edge9 right10 $
  ActionBeforeLater edge10 right11 $
  ActionBeforeLater edge11 right12 $
  ActionBeforeLater edge12 right13 $
  ActionBeforeLater edge13 right14 $
  ActionBeforeHere otherEdge14 right15 Refl (ActionOccursHere otherEdge15 common16 Refl)

0 beforeChild : Transitions cut0 cut8
beforeChild = MoreTransitions edge0 $ MoreTransitions edge1 $ MoreTransitions edge2 $
  MoreTransitions edge3 $ MoreTransitions edge4 $ MoreTransitions edge5 $
  MoreTransitions edge6 $ MoreTransitions edge7 NoTransitions

0 leftChildBirth : LocatedGeneratedRegistration 3 2 child leftTape
leftChildBirth = MkLocatedGeneratedRegistration cut8 cut9 beforeChild edge8 left9 Refl Refl

export
0 leftChildClassified : DeletedGenerationClassification Nat () () Void (const ()) names leftTape
  (MkRegistrationGeneration 3 8)
leftChildClassified = MkDeletedGenerationClassification 2 child leftChildBirth Refl $
  ActionOccursLater edge9 left10 $
  ActionOccursLater edge10 left11 $
  ActionOccursLater edge11 left12 $
  ActionOccursLater edge12 left13 $
  ActionOccursLater edge13 left14 $
  ActionOccursLater edge14 left15 $
  ActionOccursLater edge15 common16 $
  ActionOccursHere edge16 common17 Refl

0 rightChildBirth : LocatedGeneratedRegistration 3 2 child rightTape
rightChildBirth = MkLocatedGeneratedRegistration cut8 cut9 beforeChild edge8 right9 Refl Refl

export
0 rightChildClassified : DeletedGenerationClassification Nat () () Void (const ()) names rightTape
  (MkRegistrationGeneration 3 8)
rightChildClassified = MkDeletedGenerationClassification 2 child rightChildBirth Refl $
  ActionOccursLater edge9 right10 $
  ActionOccursLater edge10 right11 $
  ActionOccursLater edge11 right12 $
  ActionOccursLater edge12 right13 $
  ActionOccursLater edge13 right14 $
  ActionOccursLater otherEdge14 right15 $
  ActionOccursLater otherEdge15 common16 $
  ActionOccursHere edge16 common17 Refl
