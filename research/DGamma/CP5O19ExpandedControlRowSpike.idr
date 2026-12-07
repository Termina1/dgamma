module DGamma.CP5O19ExpandedControlRowSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlActivationSpike
import DGamma.CP5O19AttachedTransportSpike
import DGamma.CP5O19ExpandedControlControlSpike
import DGamma.CP5O19PairObservationSpike
import DGamma.CP5O20BlockResolverFrameSpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Input describes actual occurrences in the left spine, with their exact
||| actor. This restriction does not include insertions, controls or Unload.
public export
0 O19OwnedPaperActivations :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  name -> Transitions before afterState -> Type
O19OwnedPaperActivations owner spine =
  {first, last : SystemState name key value world error} ->
  (step : Transition first last) -> OccursIn step spine ->
  (PaperActivationStep step, transitionActor step = owner)

||| The row carries the original control's exact entire fiber back to its
||| reached pre-cut, and an equation for the very same chain's crossed sites.
public export
record O19ControlWordRow
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error}
  (source : Transitions initial sourceFinal) (earlier : Transitions initial before)
  (spine : Transitions before rightBefore) (right : Transition rightBefore rightAfter)
  (later : Transitions rightAfter sourceFinal)
  (controlled : name) (fiber : Fiber name key value world error) where
  constructor MkO19ControlWordRow
  controlWord : O19WordRow name key world error value protocol nameEq keyEq source earlier spine right later
  0 controlAtCut : lookupFiber @{nameEq} controlled (registry before) = Just fiber
  0 controlRowSites : o19CrossingSites (cursorDerivation (mixedRowCursor (wordRow controlWord))) =
    o19RowSites (transitionCount earlier) (transitionCount spine)

||| Consume the structurally shorter row and build the next native node
||| using the actual moved-right label and source fiber from that row.
export
0 o19ControlRowPrepend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, before, middle, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (left : Transition before middle) -> (rest : Transitions middle rightBefore) ->
  (right : Transition rightBefore rightAfter) -> (later : Transitions rightAfter sourceFinal) ->
  {controlled : name} -> {action : Action name key value world error} ->
  (fiber : Fiber name key value world error) -> O19LocalControl controlled action -> transitionAction right = action ->
  PaperActivationStep left -> Not (controlled = transitionActor left) ->
  O19ControlWordRow name key world error value protocol nameEq keyEq source
    (appendTransitions earlier (MoreTransitions left NoTransitions)) rest right later controlled fiber ->
  O19ControlWordRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions left rest) right later controlled fiber
o19ControlRowPrepend nameEq keyEq protocol source earlier left rest right later fiber control action activation distinct previous =
  case o19ActivationControlReplay nameEq keyEq protocol
    (cursorTrace (mixedRowCursor (wordRow (controlWord previous)))) earlier left
    (mixedRowRight (wordRow (controlWord previous))) (mixedRowRest (wordRow (controlWord previous)))
    (trans (sym (appendTransitionsAssociative earlier (MoreTransitions left NoTransitions)
      (MoreTransitions (mixedRowRight (wordRow (controlWord previous))) (mixedRowRest (wordRow (controlWord previous))))))
      (mixedRowDecomposition (wordRow (controlWord previous))))
    (cursorBundle (mixedRowCursor (wordRow (controlWord previous)))) activation control
    (trans (mixedRowAction (wordRow (controlWord previous))) action) distinct fiber (controlAtCut previous) of
      (diamond ** (result, beforeFound)) =>
        finish (AdjacentActivationOrchestration left (mixedRowRight (wordRow (controlWord previous))) activation
          (o19ControlOrchestration (mixedRowRight (wordRow (controlWord previous))) control
            (trans (mixedRowAction (wordRow (controlWord previous))) action))) (diamond ** result) beforeFound
  where
    0 finish :
      (orientation : AdjacentSwapOrientationEvidence left (mixedRowRight (wordRow (controlWord previous)))) ->
      (produced : (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left (mixedRowRight (wordRow (controlWord previous))) **
        AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace (mixedRowCursor (wordRow (controlWord previous))))
          earlier left (mixedRowRight (wordRow (controlWord previous))) (mixedRowRest (wordRow (controlWord previous))) diamond)) ->
      lookupFiber @{nameEq} controlled (registry before) = Just fiber ->
      O19ControlWordRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions left rest) right later controlled fiber
    finish orientation produced beforeFound =
      MkO19ControlWordRow
        (o19WordRowStepObserved nameEq keyEq protocol source earlier left rest right later (controlWord previous) orientation produced)
        beforeFound
        (trans (o19WordRowStepObservedSites nameEq keyEq protocol source earlier left rest right later (controlWord previous) orientation produced)
          (cong (\sites => sites ++ [transitionCount earlier])
            (trans (controlRowSites previous)
              (cong (\start => o19RowSites start (transitionCount rest)) (transitionPrefixLength earlier left)))))

||| Bubble one actual Retire or Remove across any finite owned paper-
||| activation spine. The only owner-side restriction is between the fixed
||| controlled name and the spine actor; every intermediate lookup and all
||| replay data are produced recursively, never passed as a row oracle.
export
0 o19BubbleControlWordRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (spine : Transitions before rightBefore) -> (right : Transition rightBefore rightAfter) ->
  (later : Transitions rightAfter sourceFinal) ->
  (appendTransitions earlier (appendTransitions spine (MoreTransitions right later)) = source) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (owner, controlled : name) -> {action : Action name key value world error} ->
  O19LocalControl controlled action -> transitionAction right = action ->
  (fiber : Fiber name key value world error) -> lookupFiber @{nameEq} controlled (registry rightBefore) = Just fiber ->
  O19OwnedPaperActivations owner spine -> Not (controlled = owner) ->
  O19ControlWordRow name key world error value protocol nameEq keyEq source earlier spine right later controlled fiber
o19BubbleControlWordRow {sourceFinal} {rightAfter} nameEq keyEq protocol source earlier NoTransitions right later
  decomposition bundle unique owner controlled control action fiber found classes distinct =
    MkO19ControlWordRow (MkO19WordRow
      (MkO19MixedRow (MkO19ReachedCursor sourceFinal source bundle unique FiniteAdjacentSwapDone)
        rightAfter right later decomposition Refl Refl Refl (Right (o19ControlOrchestration right control action)) Refl) Refl) found Refl
o19BubbleControlWordRow nameEq keyEq protocol source earlier (MoreTransitions left rest) right later
  decomposition bundle unique owner controlled control action fiber found classes distinct =
    case classes left OccursHere of
      (activation, owned) =>
        o19ControlRowPrepend nameEq keyEq protocol source earlier left rest right later fiber control action
          activation (\same => distinct (trans same owned))
          (o19BubbleControlWordRow nameEq keyEq protocol source (appendTransitions earlier (MoreTransitions left NoTransitions)) rest right later
            (trans (appendTransitionsAssociative earlier (MoreTransitions left NoTransitions)
              (appendTransitions rest (MoreTransitions right later))) decomposition) bundle unique owner controlled control action fiber found
            (\step, occurs => classes step (OccursLater occurs)) distinct)

||| Sanctioned safety can exclude a control owner when we have the exact
||| ORIGINAL generated birth IN the selected right body. This does not
||| infer distinctness of arbitrary existing children or attached roots.
export
0 o19SanctionedBirthControlDistinct :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, finalState : SystemState name key value world error} ->
  {source : Transitions initial finalState} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  {before, afterState : SystemState name key value world error} ->
  (birth : Transition before afterState) ->
  OccursIn birth (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  (controlled : name) -> (component : Component key value world error) ->
  transitionAction birth = OInsert controlled (ChildOf (actorRight swap)) component ->
  Not (controlled = actorLeft swap)
o19SanctionedBirthControlDistinct swap safety birth there controlled component inserted same =
  o20NoGeneratedChildAtOccurrence (actorLeft swap) (safetyRightDoesNotGenerateLeft safety) birth there (actorRight swap) component
    (trans inserted (cong (\child => OInsert child (ChildOf (actorRight swap)) component) same))

||| The selected right occurrence on the ACTUAL input of a row: native
||| prefix/spine split, exact action, and physical decomposition.
export
0 o19ControlRowInputOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (spine : Transitions before rightBefore) -> (right : Transition rightBefore rightAfter) ->
  (later : Transitions rightAfter sourceFinal) ->
  appendTransitions earlier (appendTransitions spine (MoreTransitions right later)) = source ->
  (action : Action name key value world error) -> transitionAction right = action ->
  LocatedActionOccurrence action source
o19ControlRowInputOccurrence {rightBefore} {rightAfter} source earlier spine right later exact action labelled =
  MkLocatedActionOccurrence rightBefore rightAfter (appendTransitions earlier spine) right later labelled
    (trans (appendTransitionsAssociative earlier spine (MoreTransitions right later)) exact)

||| The selected control's EARLY occurrence on the very same row cursor.
||| It is reconstructed from that cursor's native state, exact reached
||| transition and residual spine, not from an action-only search.
export
0 o19ControlRowTargetOccurrence :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> (earlier : Transitions initial before) ->
  {spine : Transitions before rightBefore} -> {right : Transition rightBefore rightAfter} ->
  {later : Transitions rightAfter sourceFinal} -> {controlled : name} -> {fiber : Fiber name key value world error} ->
  (row : O19ControlWordRow name key world error value protocol nameEq keyEq source earlier spine right later controlled fiber) ->
  (action : Action name key value world error) -> transitionAction right = action ->
  LocatedActionOccurrence action (cursorTrace (mixedRowCursor (wordRow (controlWord row))))
o19ControlRowTargetOccurrence {before} earlier row action labelled =
  MkLocatedActionOccurrence before (mixedRowMiddle (wordRow (controlWord row))) earlier
    (mixedRowRight (wordRow (controlWord row))) (mixedRowRest (wordRow (controlWord row)))
    (trans (mixedRowAction (wordRow (controlWord row))) labelled) (mixedRowDecomposition (wordRow (controlWord row)))

||| Use the row's exact decomposition and current bundle to observe its
||| input control's lookup; no arbitrary fiber or reached guard is given.
export
0 o19ControlRowSourceFiber :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (spine : Transitions before rightBefore) -> (right : Transition rightBefore rightAfter) ->
  (later : Transitions rightAfter sourceFinal) ->
  appendTransitions earlier (appendTransitions spine (MoreTransitions right later)) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (controlled : name) -> {action : Action name key value world error} ->
  O19LocalControl controlled action -> transitionAction right = action ->
  (fiber : Fiber name key value world error ** lookupFiber @{nameEq} controlled (registry rightBefore) = Just fiber)
o19ControlRowSourceFiber {name} {key} {world} {error} {value} nameEq keyEq protocol source earlier spine right later exact bundle controlled control action =
  o19AlignedControlSourceFiber nameEq keyEq controlled right
    (fst (alignedAppendSplit (MoreTransitions right NoTransitions) later
      (snd (alignedAppendSplit (appendTransitions earlier spine) (MoreTransitions right later)
        (replace {p = AlignedTransitions name key world error value nameEq keyEq}
          (sym (trans (appendTransitionsAssociative earlier spine (MoreTransitions right later)) exact)) (replayAligned bundle))))))
    control action

||| A restricted selected-block row. The reached control must originate in
||| the exact selected right body, and its name has an actual yielded birth
||| in that body. The latter, not mere child classification, rules out the
||| left actor. Left spine purity/ownership is the remaining local premise.
export
0 o19SanctionedBornControlRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, sourceFinal, before, rightBefore, rightAfter, birthBefore, birthAfter : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} ->
  {blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source} ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  (current : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (earlier : Transitions initial before) -> (spine : Transitions before rightBefore) ->
  (right : Transition rightBefore rightAfter) -> (later : Transitions rightAfter (cursorFinal current)) ->
  (exact : appendTransitions earlier (appendTransitions spine (MoreTransitions right later)) = cursorTrace current) ->
  (controlled : name) -> (action : Action name key value world error) ->
  O19LocalControl controlled action -> (labelled : transitionAction right = action) ->
  (birth : Transition birthBefore birthAfter) ->
  OccursIn birth (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  (component : Component key value world error) -> transitionAction birth = OInsert controlled (ChildOf (actorRight swap)) component ->
  OccursIn (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation current))
    (o19ControlRowInputOccurrence (cursorTrace current) earlier spine right later exact action labelled)))
    (blockBody (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  O19OwnedPaperActivations (actorLeft swap) spine ->
  (fiber : Fiber name key value world error **
    O19ControlWordRow name key world error value protocol nameEq keyEq (cursorTrace current) earlier spine right later controlled fiber)
o19SanctionedBornControlRow nameEq keyEq protocol swap safety current earlier spine right later exact controlled action control labelled
  birth bornHere component inserted controlOriginHere classes =
    case o19ControlRowSourceFiber nameEq keyEq protocol (cursorTrace current) earlier spine right later exact (cursorBundle current) controlled control labelled of
      (fiber ** found) => (fiber ** o19BubbleControlWordRow nameEq keyEq protocol (cursorTrace current) earlier spine right later exact
        (cursorBundle current) (cursorUnique current) (actorLeft swap) controlled control labelled fiber found classes
        (o19SanctionedBirthControlDistinct swap safety birth bornHere controlled component inserted))

||| Pull an authentic target occurrence through the actual finite chain.
||| The arithmetic is tied to the sealed origin map at EVERY node.
export
0 o19FiniteSiteOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {target : Transitions initial targetFinal} ->
  (derivation : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {action : Action name key value world error} -> (occurrence : LocatedActionOccurrence action target) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence derivation) occurrence) =
    o19SitesPull (o19CrossingSites derivation) (locatedActionOrdinal occurrence)
o19FiniteSiteOrigin FiniteAdjacentSwapDone occurrence = Refl
o19FiniteSiteOrigin (FiniteAdjacentSwapStep source earlier left right later orientation diamond result target tail) occurrence =
  trans (o19AdjacentSourceOrdinalExact (transitionCount earlier)
    (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) occurrence))
    (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence result)
      (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) occurrence)))
    (operationalOrdinalRelation (swappedOccurrenceFold result) (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) occurrence)))
    (cong (\position => fst (adjacentSwapOrdinalExhaustive (transitionCount earlier) position))
      (o19FiniteSiteOrigin tail occurrence))

||| The authentic source occurrence of the moved control is the original
||| right point, and its actual tag is preserved. No equality of tags alone
||| is used to identify repeated occurrences.
export
0 o19ControlRowOriginOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> (earlier : Transitions initial before) ->
  (spine : Transitions before rightBefore) -> {right : Transition rightBefore rightAfter} ->
  {later : Transitions rightAfter sourceFinal} -> {controlled : name} -> {fiber : Fiber name key value world error} ->
  (row : O19ControlWordRow name key world error value protocol nameEq keyEq source earlier spine right later controlled fiber) ->
  (action : Action name key value world error) -> (labelled : transitionAction right = action) ->
  (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation (mixedRowCursor (wordRow (controlWord row)))))
      (o19ControlRowTargetOccurrence earlier row action labelled)) = transitionCount earlier + transitionCount spine,
   transitionTag (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation (mixedRowCursor (wordRow (controlWord row)))))
      (o19ControlRowTargetOccurrence earlier row action labelled))) = transitionTag right)
o19ControlRowOriginOrdinal earlier spine row action labelled =
  (trans (o19FiniteSiteOrigin (cursorDerivation (mixedRowCursor (wordRow (controlWord row)))) (o19ControlRowTargetOccurrence earlier row action labelled))
    (trans (cong (\sites => o19SitesPull sites (transitionCount earlier)) (controlRowSites row))
      (trans (o19RowSitesPull (transitionCount earlier) (transitionCount spine) (transitionCount earlier))
        (o19RowPullAtStart (transitionCount earlier) (transitionCount spine)))),
   trans (replayActionTagPreserved (finiteDerivationOccurrenceCorrespondence (cursorDerivation (mixedRowCursor (wordRow (controlWord row)))))
      (o19ControlRowTargetOccurrence earlier row action labelled)) (mixedRowTag (wordRow (controlWord row))))

||| A target occurrence beyond the crossed interval retains its precise
||| pre-row ordinal through the actual suffix replays. In particular this is
||| not an arbitrary matching by action in a suffix with repeated labels.
export
0 o19ControlRowSuffixOrigin :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {earlier : Transitions initial before} ->
  {spine : Transitions before rightBefore} -> {right : Transition rightBefore rightAfter} ->
  {later : Transitions rightAfter sourceFinal} -> {controlled : name} -> {fiber : Fiber name key value world error} ->
  (row : O19ControlWordRow name key world error value protocol nameEq keyEq source earlier spine right later controlled fiber) ->
  {action : Action name key value world error} ->
  (occurrence : LocatedActionOccurrence action (cursorTrace (mixedRowCursor (wordRow (controlWord row))))) ->
  (index : Nat) -> locatedActionOrdinal occurrence = (transitionCount earlier + S (transitionCount spine)) + index ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation (mixedRowCursor (wordRow (controlWord row))))) occurrence) = locatedActionOrdinal occurrence
o19ControlRowSuffixOrigin {earlier} {spine} row occurrence index offset =
  trans (o19FiniteSiteOrigin (cursorDerivation (mixedRowCursor (wordRow (controlWord row)))) occurrence)
    (trans (cong (\sites => o19SitesPull sites (locatedActionOrdinal occurrence)) (controlRowSites row))
      (trans (o19RowSitesPull (transitionCount earlier) (transitionCount spine) (locatedActionOrdinal occurrence))
        (trans (cong (o19RowPull (transitionCount earlier) (transitionCount spine)) offset)
          (trans (o19RowPullBeyond (transitionCount earlier) (transitionCount spine) index) (sym offset)))))

||| A REAL generated suffix birth retains its exact ordinal and registration
||| identity. The specialized origin is the same all-action occurrence;
||| parent and component are not reconstructed from a raw name.
export
0 o19ControlRowSuffixBirth :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  {source : Transitions initial sourceFinal} -> {earlier : Transitions initial before} ->
  {spine : Transitions before rightBefore} -> {right : Transition rightBefore rightAfter} ->
  {later : Transitions rightAfter sourceFinal} -> {controlled, child, parent : name} ->
  {fiber : Fiber name key value world error} -> {component : Component key value world error} ->
  (row : O19ControlWordRow name key world error value protocol nameEq keyEq source earlier spine right later controlled fiber) ->
  (birth : LocatedGeneratedRegistration child parent component (cursorTrace (mixedRowCursor (wordRow (controlWord row))))) ->
  (index : Nat) -> locatedActionOrdinal (generatedRegistrationActionOccurrence birth) = (transitionCount earlier + S (transitionCount spine)) + index ->
  registrationGeneration (replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence (cursorDerivation (mixedRowCursor (wordRow (controlWord row))))) birth) = registrationGeneration birth
o19ControlRowSuffixBirth {child} row birth index cut =
  cong (MkRegistrationGeneration child)
    (trans (cong locatedActionOrdinal
      (replayGeneratedActionOriginCoherent (finiteDerivationOccurrenceCorrespondence (cursorDerivation (mixedRowCursor (wordRow (controlWord row))))) birth))
      (o19ControlRowSuffixOrigin row (generatedRegistrationActionOccurrence birth) index cut))

||| Opposite one-sided row: a right paper activation crosses a spine of
||| actual foreign Retire/Remove actions. Classes carry local names and
||| inequalities only, never resolver results, replays or recursive products.
export
0 o19BubbleActivationOverControls :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (spine : Transitions before rightBefore) -> (right : Transition rightBefore rightAfter) ->
  (later : Transitions rightAfter sourceFinal) ->
  appendTransitions earlier (appendTransitions spine (MoreTransitions right later)) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  PaperActivationStep right ->
  ({first, last : SystemState name key value world error} -> (step : Transition first last) -> OccursIn step spine ->
     (controlled : name ** (action : Action name key value world error **
       (O19LocalControl controlled action, transitionAction step = action, Not (controlled = transitionActor right))))) ->
  (row : O19WordRow name key world error value protocol nameEq keyEq source earlier spine right later **
    o19CrossingSites (cursorDerivation (mixedRowCursor (wordRow row))) = o19RowSites (transitionCount earlier) (transitionCount spine))
o19BubbleActivationOverControls {sourceFinal} {rightAfter} nameEq keyEq protocol source earlier NoTransitions right later exact bundle unique activation classes =
  (MkO19WordRow (MkO19MixedRow (MkO19ReachedCursor sourceFinal source bundle unique FiniteAdjacentSwapDone)
    rightAfter right later exact Refl Refl Refl (Left activation) Refl) Refl ** Refl)
o19BubbleActivationOverControls nameEq keyEq protocol source earlier (MoreTransitions left rest) right later exact bundle unique activation classes =
  case o19BubbleActivationOverControls nameEq keyEq protocol source (appendTransitions earlier (MoreTransitions left NoTransitions)) rest right later
    (trans (appendTransitionsAssociative earlier (MoreTransitions left NoTransitions) (appendTransitions rest (MoreTransitions right later))) exact)
    bundle unique activation (\step, occurs => classes step (OccursLater occurs)) of
      (previous ** oldSites) => case classes left OccursHere of
        (controlled ** (action ** (control, labelled, distinct))) =>
          extend previous oldSites control labelled distinct
  where
    0 extend :
      (previous : O19WordRow name key world error value protocol nameEq keyEq source (appendTransitions earlier (MoreTransitions left NoTransitions)) rest right later) ->
      o19CrossingSites (cursorDerivation (mixedRowCursor (wordRow previous))) = o19RowSites (transitionCount (appendTransitions earlier (MoreTransitions left NoTransitions))) (transitionCount rest) ->
      {controlled : name} -> {action : Action name key value world error} ->
      O19LocalControl controlled action -> transitionAction left = action -> Not (controlled = transitionActor right) ->
      (row : O19WordRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions left rest) right later **
        o19CrossingSites (cursorDerivation (mixedRowCursor (wordRow row))) = o19RowSites (transitionCount earlier) (transitionCount (MoreTransitions left rest)))
    extend previous sites control labelled distinct =
      finish (o19PaperActivationRelabel right (mixedRowRight (wordRow previous)) (mixedRowAction (wordRow previous)) (mixedRowTag (wordRow previous)) activation)
      where
        0 finish : PaperActivationStep (mixedRowRight (wordRow previous)) ->
          (row : O19WordRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions left rest) right later **
            o19CrossingSites (cursorDerivation (mixedRowCursor (wordRow row))) = o19RowSites (transitionCount earlier) (transitionCount (MoreTransitions left rest)))
        finish reached =
          case o19ControlActivationReplay nameEq keyEq protocol (cursorTrace (mixedRowCursor (wordRow previous)))
            earlier left (mixedRowRight (wordRow previous)) (mixedRowRest (wordRow previous))
            (trans (sym (appendTransitionsAssociative earlier (MoreTransitions left NoTransitions) (MoreTransitions (mixedRowRight (wordRow previous)) (mixedRowRest (wordRow previous))))) (mixedRowDecomposition (wordRow previous)))
            (cursorBundle (mixedRowCursor (wordRow previous))) control labelled reached
            (\same => distinct (trans same (mixedRowActor (wordRow previous)))) of
              (_ ** (diamond ** (result, found, movedFound))) =>
                (o19WordRowStepObserved nameEq keyEq protocol source earlier left rest right later previous
                  (AdjacentOrchestrationActivation left (mixedRowRight (wordRow previous)) (o19ControlOrchestration left control labelled) reached) (diamond ** result) **
                 trans (o19WordRowStepObservedSites nameEq keyEq protocol source earlier left rest right later previous
                   (AdjacentOrchestrationActivation left (mixedRowRight (wordRow previous)) (o19ControlOrchestration left control labelled) reached) (diamond ** result))
                   (cong (\points => points ++ [transitionCount earlier])
                     (trans sites (cong (\start => o19RowSites start (transitionCount rest)) (transitionPrefixLength earlier left)))))

||| Prepend one native child control to the left of a Retire row. This is
||| the real new O/O row node, including its reached fiber and exact sites.
export
0 o19ControlRetireRowPrepend :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, before, middle, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (left : Transition before middle) -> (rest : Transitions middle rightBefore) ->
  (right : Transition rightBefore rightAfter) -> (later : Transitions rightAfter sourceFinal) ->
  {leftName, rightName, leftParent : name} -> {leftAction : Action name key value world error} -> {rightFiber : Fiber name key value world error} ->
  O19LocalControl leftName leftAction -> transitionAction left = leftAction -> transitionAction right = ORetire rightName ->
  Not (rightName = leftName) -> (leftFiber : Fiber name key value world error) ->
  lookupFiber @{nameEq} leftName (registry before) = Just leftFiber -> fiberParent leftFiber = ChildOf leftParent ->
  O19ControlWordRow name key world error value protocol nameEq keyEq source
    (appendTransitions earlier (MoreTransitions left NoTransitions)) rest right later rightName rightFiber ->
  O19ControlWordRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions left rest) right later rightName rightFiber
o19ControlRetireRowPrepend nameEq keyEq protocol source earlier left rest right later control labelled retired distinct leftFiber leftFound parent previous =
  cross (trans (sym (appendTransitionsAssociative earlier (MoreTransitions left NoTransitions)
    (MoreTransitions (mixedRowRight (wordRow (controlWord previous))) (mixedRowRest (wordRow (controlWord previous))))))
    (mixedRowDecomposition (wordRow (controlWord previous))))
  where
    0 cross : appendTransitions earlier (MoreTransitions left (MoreTransitions (mixedRowRight (wordRow (controlWord previous))) (mixedRowRest (wordRow (controlWord previous))))) = cursorTrace (mixedRowCursor (wordRow (controlWord previous))) ->
      O19ControlWordRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions left rest) right later rightName rightFiber
    cross exact =
      case o19ChildControlRetireReplay nameEq keyEq protocol (cursorTrace (mixedRowCursor (wordRow (controlWord previous)))) earlier left
        (mixedRowRight (wordRow (controlWord previous))) (mixedRowRest (wordRow (controlWord previous))) exact
        (cursorBundle (mixedRowCursor (wordRow (controlWord previous)))) control labelled
        (trans (mixedRowAction (wordRow (controlWord previous))) retired) distinct leftFiber leftFound parent of
          (diamond ** result) =>
            case o19RightControlBeforeSwap nameEq keyEq rightName left (mixedRowRight (wordRow (controlWord previous)))
              (fst (o19SourcePairFacts nameEq keyEq protocol (cursorTrace (mixedRowCursor (wordRow (controlWord previous)))) earlier left
                (mixedRowRight (wordRow (controlWord previous))) (mixedRowRest (wordRow (controlWord previous))) exact
                (cursorBundle (mixedRowCursor (wordRow (controlWord previous))))))
              diamond rightFiber (controlAtCut previous)
              (\same => distinct (trans same (trans (cong actionOwner labelled) (o19ControlOwner control)))) of
                (beforeFound, movedAction, movedTag) =>
                  finish beforeFound (AdjacentOrchestrationOrchestration left (mixedRowRight (wordRow (controlWord previous)))
                    (o19ControlOrchestration left control labelled) (PaperRetireStep (trans (mixedRowAction (wordRow (controlWord previous))) retired))) (diamond ** result)
      where
        0 finish : lookupFiber @{nameEq} rightName (registry before) = Just rightFiber ->
          (orientation : AdjacentSwapOrientationEvidence left (mixedRowRight (wordRow (controlWord previous)))) ->
          (produced : (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left (mixedRowRight (wordRow (controlWord previous))) **
            AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace (mixedRowCursor (wordRow (controlWord previous))))
              earlier left (mixedRowRight (wordRow (controlWord previous))) (mixedRowRest (wordRow (controlWord previous))) diamond)) ->
          O19ControlWordRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions left rest) right later rightName rightFiber
        finish beforeFound orientation produced =
          MkO19ControlWordRow (o19WordRowStepObserved nameEq keyEq protocol source earlier left rest right later (controlWord previous) orientation produced)
            beforeFound
            (trans (o19WordRowStepObservedSites nameEq keyEq protocol source earlier left rest right later (controlWord previous) orientation produced)
              (cong (\sites => sites ++ [transitionCount earlier]) (trans (controlRowSites previous)
                (cong (\start => o19RowSites start (transitionCount rest)) (transitionPrefixLength earlier left)))))

||| Real mixed row: a right Retire crosses native activations and native
||| child Retire/Remove. Its broader left-side schema is checked at exact
||| occurrences and includes the required local name and parent checks.
export
0 o19BubbleRetireOverMixed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (spine : Transitions before rightBefore) -> (right : Transition rightBefore rightAfter) ->
  (later : Transitions rightAfter sourceFinal) ->
  appendTransitions earlier (appendTransitions spine (MoreTransitions right later)) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (controlled, leftParent : name) -> transitionAction right = ORetire controlled ->
  (fiber : Fiber name key value world error) -> lookupFiber @{nameEq} controlled (registry rightBefore) = Just fiber ->
  ({first, last : SystemState name key value world error} -> (step : Transition first last) -> OccursIn step spine ->
     Either (PaperActivationStep step, Not (controlled = transitionActor step))
       (child : name ** (action : Action name key value world error ** (childFiber : Fiber name key value world error **
         (O19LocalControl child action, transitionAction step = action, Not (controlled = child),
          lookupFiber @{nameEq} child (registry first) = Just childFiber, fiberParent childFiber = ChildOf leftParent))))) ->
  O19ControlWordRow name key world error value protocol nameEq keyEq source earlier spine right later controlled fiber
o19BubbleRetireOverMixed {sourceFinal} {rightAfter} nameEq keyEq protocol source earlier NoTransitions right later exact bundle unique controlled leftParent retired fiber found classes =
  MkO19ControlWordRow (MkO19WordRow (MkO19MixedRow
    (MkO19ReachedCursor sourceFinal source bundle unique FiniteAdjacentSwapDone) rightAfter right later exact Refl Refl Refl
      (Right (PaperRetireStep retired)) Refl) Refl) found Refl
o19BubbleRetireOverMixed nameEq keyEq protocol source earlier (MoreTransitions left rest) right later exact bundle unique controlled leftParent retired fiber found classes =
  extend (o19BubbleRetireOverMixed nameEq keyEq protocol source (appendTransitions earlier (MoreTransitions left NoTransitions)) rest right later
    (trans (appendTransitionsAssociative earlier (MoreTransitions left NoTransitions) (appendTransitions rest (MoreTransitions right later))) exact)
    bundle unique controlled leftParent retired fiber found (\step, occurs => classes step (OccursLater occurs)))
  where
    0 extend : O19ControlWordRow name key world error value protocol nameEq keyEq source (appendTransitions earlier (MoreTransitions left NoTransitions)) rest right later controlled fiber ->
      O19ControlWordRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions left rest) right later controlled fiber
    extend previous = case classes left OccursHere of
      Left (activation, distinct) => o19ControlRowPrepend nameEq keyEq protocol source earlier left rest right later fiber LocalRetire retired activation distinct previous
      Right (child ** (action ** (childFiber ** (control, labelled, distinct, childFound, parent)))) =>
        o19ControlRetireRowPrepend nameEq keyEq protocol source earlier left rest right later control labelled retired distinct childFiber childFound parent previous

||| Native right Remove excludes the single owner of ANY nonempty owned
||| paper-activation spine: its actual last activation leaves it installed.
export
0 o19ControlRemoveRowDistinct :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, before, middle, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (head : Transition before middle) -> (rest : Transitions middle rightBefore) -> (right : Transition rightBefore rightAfter) ->
  (later : Transitions rightAfter sourceFinal) ->
  appendTransitions earlier (appendTransitions (MoreTransitions head rest) (MoreTransitions right later)) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (owner, controlled : name) -> transitionAction right = ORemove controlled ->
  O19OwnedPaperActivations owner (MoreTransitions head rest) -> Not (controlled = owner)
o19ControlRemoveRowDistinct nameEq keyEq protocol source earlier head NoTransitions right later exact bundle owner controlled action classes same =
  case classes head OccursHere of
    (activation, owned) => o19ActivationRemoveDistinct nameEq keyEq controlled head right
      (fst (o19SourcePairFacts nameEq keyEq protocol source earlier head right later exact bundle)) activation action (trans same (sym owned))
o19ControlRemoveRowDistinct nameEq keyEq protocol source earlier head (MoreTransitions next tail) right later exact bundle owner controlled action classes same =
  o19ControlRemoveRowDistinct nameEq keyEq protocol source (appendTransitions earlier (MoreTransitions head NoTransitions)) next tail right later
    (trans (appendTransitionsAssociative earlier (MoreTransitions head NoTransitions) (appendTransitions (MoreTransitions next tail) (MoreTransitions right later))) exact)
    bundle owner controlled action (\step, occurs => classes step (OccursLater occurs)) same

||| Nonempty owned-activation / Remove row without an extra owner or lookup
||| premise. The current trace itself supplies both; the row is otherwise
||| restricted to the exact paper-activation spine and the actual Remove.
export
0 o19BubbleOwnedRemove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {initial, sourceFinal, before, middle, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions initial sourceFinal) -> (earlier : Transitions initial before) ->
  (head : Transition before middle) -> (rest : Transitions middle rightBefore) -> (right : Transition rightBefore rightAfter) ->
  (later : Transitions rightAfter sourceFinal) ->
  appendTransitions earlier (appendTransitions (MoreTransitions head rest) (MoreTransitions right later)) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (owner, controlled : name) -> transitionAction right = ORemove controlled ->
  O19OwnedPaperActivations owner (MoreTransitions head rest) ->
  (fiber : Fiber name key value world error **
    O19ControlWordRow name key world error value protocol nameEq keyEq source earlier (MoreTransitions head rest) right later controlled fiber)
o19BubbleOwnedRemove nameEq keyEq protocol source earlier head rest right later exact bundle unique owner controlled action classes =
  case o19ControlRowSourceFiber nameEq keyEq protocol source earlier (MoreTransitions head rest) right later exact bundle controlled LocalRemove action of
    (fiber ** found) => (fiber ** o19BubbleControlWordRow nameEq keyEq protocol source earlier (MoreTransitions head rest) right later exact
      bundle unique owner controlled LocalRemove action fiber found classes
      (o19ControlRemoveRowDistinct nameEq keyEq protocol source earlier head rest right later exact bundle owner controlled action classes))
