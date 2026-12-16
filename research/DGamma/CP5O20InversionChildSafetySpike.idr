module DGamma.CP5O20InversionChildSafetySpike

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19AttachedPairsSpike
import DGamma.CP5O20SupportedReferenceSpike
import DGamma.CP5O20ReferenceDescentSpike
import DGamma.CP5O20SafeBlockSelectionSpike
import DGamma.CP5O20SupportedBirthBridgeSpike
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceCrossTraceSpike
import DGamma.CP5UniqueRawNameInsertions
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A genuine REPLAYED generated birth induces the supported parent edge in
||| the ORIGINAL fixed reference. Both origin maps and original raw freshness
||| are consumed; the replayed endpoint metadata is never guessed.
export
0 o20ReplayedBirthSupportPath :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal, replayedFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  (replayed : Transitions initial replayedFinal) ->
  ActionRegistrationReplayCorrespondence name key world error value (canonicalTrace (canonicalSchedule capital)) replayed ->
  (parent, child : name) -> (component : Component key value world error) ->
  LocatedGeneratedRegistration child parent component replayed ->
  (fiber : Fiber name key value world error) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry originalFinal) = Just fiber) ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} parent originalFinal = True) ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} child originalFinal = True) ->
  O20SupportedPath name key world error value nameEq keyEq originalFinal parent child
o20ReplayedBirthSupportPath {name} {key} {world} {error} {value} nameEq keyEq protocol
  original capital unique replayed occurrences parent child component birth fiber found parentSupported childSupported =
    O20SupportedOne parentSupported childSupported (SupportParent (MkParentSupportEdge fiber found
      (sym (cong fst (canonicalGeneratedOriginMetadata name key world error value nameEq keyEq protocol
        original capital unique child parent component (replayGeneratedRegistrationOrigin occurrences birth) fiber found)))))

||| Eliminate an explicitly observed ORIGINAL child lookup. Absent contradicts
||| accepted support=active; present gives D1's exact original parent edge.
export
0 o20IncomparableBirthObserved :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal, replayedFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  (replayed : Transitions initial replayedFinal) ->
  ActionRegistrationReplayCorrespondence name key world error value (canonicalTrace (canonicalSchedule capital)) replayed ->
  (parent, child : name) -> (component : Component key value world error) ->
  LocatedGeneratedRegistration child parent component replayed ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} parent originalFinal = True) ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} child originalFinal = True) ->
  Not (O20SupportedPath name key world error value nameEq keyEq originalFinal parent child) ->
  (observed : Maybe (Fiber name key value world error)) ->
  (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry originalFinal) = observed) -> Void
o20IncomparableBirthObserved {name} {key} {world} {error} {value} {originalFinal} nameEq keyEq protocol
  original capital unique replayed occurrences parent child component birth parentSupported childSupported noPath Nothing found =
    absurd (trans
      (sym (the (supportedActiveAt {name} {key} {value} {world} {error} @{nameEq} child originalFinal = False)
        (rewrite found in Refl)))
      (trans (sym (replaySupportMatchesActive (chainReplayCapital (capitalPremises capital)) child)) childSupported))
o20IncomparableBirthObserved nameEq keyEq protocol original capital unique replayed occurrences parent child component birth
  parentSupported childSupported noPath (Just fiber) found =
    noPath (o20ReplayedBirthSupportPath nameEq keyEq protocol original capital unique replayed occurrences
      parent child component birth fiber found parentSupported childSupported)

||| Supported-reference incomparability excludes EVERY actual replayed birth
||| of this child by this parent. Original lookup is observed here, not supplied.
export
0 o20IncomparableReplayedBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal, replayedFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  (replayed : Transitions initial replayedFinal) ->
  ActionRegistrationReplayCorrespondence name key world error value (canonicalTrace (canonicalSchedule capital)) replayed ->
  (parent, child : name) ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} parent originalFinal = True) ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} child originalFinal = True) ->
  Not (O20SupportedPath name key world error value nameEq keyEq originalFinal parent child) ->
  (component : Component key value world error) -> LocatedGeneratedRegistration child parent component replayed -> Void
o20IncomparableReplayedBirth {name} {key} {world} {error} {value} {originalFinal} nameEq keyEq protocol
  original capital unique replayed occurrences parent child parentSupported childSupported noPath component birth =
    o20IncomparableBirthObserved nameEq keyEq protocol original capital unique replayed occurrences parent child component birth
      parentSupported childSupported noPath (lookupFiber {name} {key} {value} {world} {error} @{nameEq} child (registry originalFinal)) Refl

||| Lift the SAME generated birth through one real preceding transition.
export
0 o20GeneratedBirthPrepend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, finalState : SystemState name key value world error} ->
  (step : Transition first middle) -> (rest : Transitions middle finalState) ->
  {child, parent : name} -> {component : Component key value world error} ->
  LocatedGeneratedRegistration child parent component rest ->
  LocatedGeneratedRegistration child parent component (MoreTransitions step rest)
o20GeneratedBirthPrepend step rest (MkLocatedGeneratedRegistration before afterState prior birth later action exact) =
  MkLocatedGeneratedRegistration before afterState (MoreTransitions step prior) birth later action (cong (MoreTransitions step) exact)

||| Extend a located birth by the actual following suffix without changing
||| its before-cut, action, or local occurrence.
export
0 o20GeneratedBirthAppend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, finalState : SystemState name key value world error} ->
  (trace : Transitions first middle) -> (following : Transitions middle finalState) ->
  {child, parent : name} -> {component : Component key value world error} ->
  LocatedGeneratedRegistration child parent component trace ->
  LocatedGeneratedRegistration child parent component (appendTransitions trace following)
o20GeneratedBirthAppend trace following (MkLocatedGeneratedRegistration before afterState prior birth later action exact) =
  MkLocatedGeneratedRegistration before afterState prior birth (appendTransitions later following) action
    (trans (sym (appendTransitionsAssociative prior (MoreTransitions birth later) following))
      (cong (\candidate => appendTransitions candidate following) exact))

||| Structural lifting through the actual preceding trace, never a scalar
||| position chosen independently of the occurrence's trace spine.
export
0 o20GeneratedBirthAfterTrace :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, middle, finalState : SystemState name key value world error} ->
  (prior : Transitions first middle) -> (trace : Transitions middle finalState) ->
  {child, parent : name} -> {component : Component key value world error} ->
  LocatedGeneratedRegistration child parent component trace ->
  LocatedGeneratedRegistration child parent component (appendTransitions prior trace)
o20GeneratedBirthAfterTrace NoTransitions trace birth = birth
o20GeneratedBirthAfterTrace (MoreTransitions step rest) trace birth =
  o20GeneratedBirthPrepend step (appendTransitions rest trace) (o20GeneratedBirthAfterTrace rest trace birth)

||| A birth in the selected physical block is a birth of the SAME replayed
||| whole trace, authenticated by the decomposition owned by that block.
export
0 o20GeneratedBirthInBlock :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor, child, parent : name} ->
  {component : Component key value world error} ->
  {initial, finalState : SystemState name key value world error} -> {trace : Transitions initial finalState} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace) ->
  LocatedGeneratedRegistration child parent component (blockBody block) ->
  LocatedGeneratedRegistration child parent component trace
o20GeneratedBirthInBlock {child} {parent} {component} block birth =
  replace {p = \candidate => LocatedGeneratedRegistration child parent component candidate} (blockDecomposition block)
    (o20GeneratedBirthAfterTrace (traceBeforeBlock block)
      (MoreTransitions (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block)))
      (o20GeneratedBirthPrepend (beginTransition (blockOpening block)) (appendTransitions (blockBody block) (traceAfterBlock block))
        (o20GeneratedBirthAppend (blockBody block) (traceAfterBlock block) birth)))

0 o20AttachedHeadExclusion :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor, forbidden : name} ->
  {nameEq : DecEq name} ->
  {coreFirst, coreLast, first, middle, finalState : SystemState name key value world error} ->
  {core : Transitions coreFirst coreLast} ->
  (step : Transition first middle) -> (rest : Transitions middle finalState) ->
  O19AttachedEdge name key world error value nameEq actor core step ->
  ((component : Component key value world error) -> LocatedGeneratedRegistration forbidden actor component (MoreTransitions step rest) -> Void) ->
  (parent : name) -> (component : Component key value world error) ->
  transitionAction step = OInsert forbidden (ChildOf parent) component -> Void
o20AttachedHeadExclusion step rest (AttachedLifecycle lifecycle owned) excluded parent component same =
  absurd (trans (sym (cong isLifecycleAction same)) lifecycle)
o20AttachedHeadExclusion step rest (AttachedChildInsert child birthComponent yielded) excluded parent component same =
  case trans (sym yielded) same of
    Refl => excluded component (MkLocatedGeneratedRegistration _ _ NoTransitions step rest same Refl)
o20AttachedHeadExclusion step rest (AttachedChildRetire child fiber found owned controlled) excluded parent component same =
  case trans (sym controlled) same of Refl impossible
o20AttachedHeadExclusion step rest (AttachedChildRemove child fiber found owned controlled) excluded parent component same =
  case trans (sym controlled) same of Refl impossible
o20AttachedHeadExclusion step rest (AttachedRootInsert root birthComponent prior inserted forced) excluded parent component same =
  case trans (sym inserted) same of Refl impossible
o20AttachedHeadExclusion step rest (AttachedRootRetire root fiber prior bundled found owned controlled) excluded parent component same =
  case trans (sym controlled) same of Refl impossible
o20AttachedHeadExclusion step rest (AttachedRootRemove root fiber prior bundled found owned controlled) excluded parent component same =
  case trans (sym controlled) same of Refl impossible

0 o20NoGeneratedFromAttachedScan :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor, forbidden : name} ->
  {nameEq : DecEq name} ->
  {coreFirst, coreLast, first, finalState : SystemState name key value world error} ->
  {core : Transitions coreFirst coreLast} ->
  (trace : Transitions first finalState) -> O19AttachedScan name key world error value nameEq actor core trace ->
  ((component : Component key value world error) -> LocatedGeneratedRegistration forbidden actor component trace -> Void) ->
  NoGeneratedChild forbidden trace
o20NoGeneratedFromAttachedScan NoTransitions AttachedScanEnd excluded = NoGeneratedChildEnd
o20NoGeneratedFromAttachedScan (MoreTransitions step rest) (AttachedScanStep _ _ edge later) excluded =
  NoGeneratedChildStep step rest (o20AttachedHeadExclusion step rest edge excluded)
    (o20NoGeneratedFromAttachedScan rest later
      (\component, birth => excluded component (o20GeneratedBirthPrepend step rest birth)))

||| Only a yielded child insertion can register a child of the selected actor.
||| Controls and attached root insertions are checked but cannot supply that
||| birth. Scan the complete production body, not a coerced legacy body.
export
0 o20NoGeneratedFromActorBirth :
  {name, key, world, error : Type} -> {value : key -> Type} -> {actor, forbidden : name} ->
  {nameEq : DecEq name} ->
  {first, finalState : SystemState name key value world error} ->
  (trace : Transitions first finalState) -> ActorLifecycleOnly nameEq actor trace ->
  ((component : Component key value world error) -> LocatedGeneratedRegistration forbidden actor component trace -> Void) ->
  NoGeneratedChild forbidden trace
o20NoGeneratedFromActorBirth {nameEq} {actor} trace only excluded =
  case o19ObserveAttachedBody nameEq actor trace only of
    ObservedCoreBody core scan => o20NoGeneratedFromAttachedScan core scan excluded
    ObservedBundledBody core bundle scan =>
      o20NoGeneratedFromAttachedScan (appendTransitions core bundle) scan excluded

||| Supported incomparability now PRODUCES one physical block's complete
||| child-exclusion clause, using actual body grammar and both origin maps.
export
0 o20IncomparableBlockChildSafety :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal, replayedFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  (replayed : Transitions initial replayedFinal) ->
  ActionRegistrationReplayCorrespondence name key world error value (canonicalTrace (canonicalSchedule capital)) replayed ->
  (parent, child : name) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq parent replayed) ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} parent originalFinal = True) ->
  (isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} child originalFinal = True) ->
  Not (O20SupportedPath name key world error value nameEq keyEq originalFinal parent child) ->
  NoGeneratedChild child (blockBody block)
o20IncomparableBlockChildSafety nameEq keyEq protocol original capital unique replayed occurrences
  parent child block parentSupported childSupported noPath =
    o20NoGeneratedFromActorBirth (blockBody block) (blockActorOnly block)
      (\component, birth => o20IncomparableReplayedBirth nameEq keyEq protocol original capital unique replayed occurrences
        parent child parentSupported childSupported noPath component (o20GeneratedBirthInBlock block birth))

||| Every reached actor remains supported in the ORIGINAL fixed reference.
||| Membership is transported through the fixed goal back to the initial
||| accepted canonical enumeration, whose support soundness is producer-owned.
export
0 o20ReachedReferenceSupport :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {initial, originalFinal : SystemState name key value world error} -> {original : Transitions initial originalFinal} ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  {reachedOrder, goalOrder : List name} ->
  O20SupportedReferenceOrders name key world error value nameEq keyEq originalFinal (supportOrder (canonicalSchedule capital)) goalOrder ->
  O20SupportedReferenceOrders name key world error value nameEq keyEq originalFinal reachedOrder goalOrder ->
  (selected : name) -> Elem selected reachedOrder ->
  isSupported {name} {key} {value} {world} {error} @{nameEq} @{keyEq} selected originalFinal = True
o20ReachedReferenceSupport capital originalReference reachedReference selected inside =
  orderSound (supportLinearization (canonicalSchedule capital)) selected
    (referenceMembersBackward originalReference selected (referenceMembersForward reachedReference selected inside))

||| BOTH physical child-exclusion clauses at the ACTUAL reached adjacent
||| inversion. Origin correspondence comes from the supplied sealed operational
||| chain; support and incomparability come from its fixed reference invariant.
||| No child exclusion, lookup, component equation, or birth oracle is an input.
export
0 o20ReachedInversionChildSafety :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  {initial, originalFinal, replayedFinal : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (capital : IndependentCanonicalSchedule name key world error value protocol nameEq keyEq original) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq original ->
  {reachedOrder, goalOrder, swappedOrder : List name} ->
  O20SupportedReferenceOrders name key world error value nameEq keyEq originalFinal (supportOrder (canonicalSchedule capital)) goalOrder ->
  O20SupportedReferenceOrders name key world error value nameEq keyEq originalFinal reachedOrder goalOrder ->
  (replayed : Transitions initial replayedFinal) ->
  {certificate : CertifiedActorPermutation name (supportOrder (canonicalSchedule capital)) reachedOrder} ->
  OperationalActorPermutation name key world error value protocol nameEq keyEq certificate
    (canonicalTrace (canonicalSchedule capital)) (canonicalActorBlockDecomposition capital) (canonicalReplayPremises capital) replayed ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq reachedOrder replayed) ->
  (swap : AdjacentActorOrderSwap name reachedOrder swappedOrder) ->
  BeforeIn (actorRight swap) (actorLeft swap) goalOrder ->
  (NoGeneratedChild (actorRight swap) (blockBody (decomposedBlock blocks (actorLeft swap) (fst (o20ChosenActorFacts swap)))),
   NoGeneratedChild (actorLeft swap) (blockBody (decomposedBlock blocks (actorRight swap) (fst (snd (o20ChosenActorFacts swap))))))
o20ReachedInversionChildSafety nameEq keyEq protocol original capital unique originalReference reachedReference
  replayed operational blocks swap reverseGoal =
    (o20IncomparableBlockChildSafety nameEq keyEq protocol original capital unique replayed
      (operationalPermutationOccurrenceCorrespondence operational) (actorLeft swap) (actorRight swap)
      (decomposedBlock blocks (actorLeft swap) (fst (o20ChosenActorFacts swap)))
      (o20ReachedReferenceSupport capital originalReference reachedReference (actorLeft swap) (fst (o20ChosenActorFacts swap)))
      (o20ReachedReferenceSupport capital originalReference reachedReference (actorRight swap) (fst (snd (o20ChosenActorFacts swap))))
      (fst (o20ReferenceIncomparable swap reachedReference reverseGoal)),
     o20IncomparableBlockChildSafety nameEq keyEq protocol original capital unique replayed
      (operationalPermutationOccurrenceCorrespondence operational) (actorRight swap) (actorLeft swap)
      (decomposedBlock blocks (actorRight swap) (fst (snd (o20ChosenActorFacts swap))))
      (o20ReachedReferenceSupport capital originalReference reachedReference (actorRight swap) (fst (snd (o20ChosenActorFacts swap))))
      (o20ReachedReferenceSupport capital originalReference reachedReference (actorLeft swap) (fst (o20ChosenActorFacts swap)))
      (snd (o20ReferenceIncomparable swap reachedReference reverseGoal)))
