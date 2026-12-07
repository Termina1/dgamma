module DGamma.CP5O19ExpandedCartesianSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19PhysicalOriginSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianColumnsSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19CartesianNumericSpike
import DGamma.CP5O19CartesianWordRowSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.CP5O19AdjacentReplayProducerSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19MixedRowDispatcherSpike
import DGamma.CP5O19PairObservationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19ExpandedControlRowSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.CP5O19ActualCartesianSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 O19LocalLabels :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (label : Action name key value world error -> RuleTag -> Type) -> Transitions first last -> Type
O19LocalLabels label trace = {action : _} -> (occurrence : LocatedActionOccurrence action trace) ->
  label action (transitionTag (locatedTransition occurrence))

export
0 o19LocatedNativeTag :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, before, afterState : SystemState name key value world error} ->
  (trace : Transitions first last) -> (step : Transition before afterState) -> OccursIn step trace ->
  (location : LocatedActionOccurrence (transitionAction step) trace **
    transitionTag (locatedTransition location) = transitionTag step)
o19LocatedNativeTag (MoreTransitions _ tail) step OccursHere =
  (MkLocatedActionOccurrence _ _ NoTransitions step tail Refl Refl ** Refl)
o19LocatedNativeTag (MoreTransitions head tail) step (OccursLater there) =
  case o19LocatedNativeTag tail step there of
    (MkLocatedActionOccurrence foundBefore foundAfter earlier found later exact split ** same) =>
      (MkLocatedActionOccurrence foundBefore foundAfter (MoreTransitions head earlier)
        found later exact (cong (MoreTransitions head) split) ** same)

public export
data O19OwnedPaperLabel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> Action name key value world error -> RuleTag -> Type where
  OwnedBeginLabel : {name, key, world, error : Type} -> {value : key -> Type} -> {owner : name} ->
    O19OwnedPaperLabel {name} {key} {world} {error} {value} owner (LBegin owner) LBeginTag
  OwnedIterLabel : {name, key, world, error : Type} -> {value : key -> Type} -> {owner : name} ->
    O19OwnedPaperLabel {name} {key} {world} {error} {value} owner (LAdvance owner) LIterTag
  OwnedFinishLabel : {name, key, world, error : Type} -> {value : key -> Type} -> {owner : name} ->
    O19OwnedPaperLabel {name} {key} {world} {error} {value} owner (LAdvance owner) LFinishTag

||| Only local executable crossing classes. Production core parenting is
||| separate; Retire and Remove need no extra lookup premise here.
public export
data O19ExpandedRightLabel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  name -> name -> Action name key value world error -> RuleTag -> Type where
  ExpandedPaperLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
    {left, right : name} -> {action : Action name key value world error} -> {tag : RuleTag} ->
    O19OwnedPaperLabel right action tag -> O19ExpandedRightLabel left right action tag
  ExpandedChildLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
    {left, right : name} -> (child : name) -> (component : Component key value world error) ->
    Not (child = left) -> O19ExpandedRightLabel left right (OInsert child (ChildOf right) component) OInsertTag
  ExpandedControlLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
    {left, right : name} -> (controlled : name) -> {action : Action name key value world error} -> {tag : RuleTag} ->
    O19LocalControl controlled action -> Not (controlled = left) -> O19ExpandedRightLabel left right action tag

export
0 o19PaperFromLabel :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} -> {owner : name} ->
  (step : Transition before afterState) -> (action : Action name key value world error) -> (tag : RuleTag) ->
  transitionAction step = action -> transitionTag step = tag -> O19OwnedPaperLabel owner action tag ->
  (PaperActivationStep step, transitionActor step = owner)
o19PaperFromLabel step _ _ exact tagged OwnedBeginLabel =
  (PaperBeginStep exact tagged, trans (o19TransitionActorOwner step) (cong actionOwner exact))
o19PaperFromLabel step _ _ exact tagged OwnedIterLabel =
  (PaperIterStep exact tagged, trans (o19TransitionActorOwner step) (cong actionOwner exact))
o19PaperFromLabel step _ _ exact tagged OwnedFinishLabel =
  (PaperFinishStep exact tagged, trans (o19TransitionActorOwner step) (cong actionOwner exact))

export
0 o19OwnedActivationsFromLabels :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {before, afterState : SystemState name key value world error} ->
  (owner : name) -> (spine : Transitions before afterState) ->
  O19LocalLabels (O19OwnedPaperLabel owner) spine -> O19OwnedPaperActivations owner spine
o19OwnedActivationsFromLabels owner spine classes step member =
  case o19LocatedNativeTag spine step member of
    (loc ** tag) => o19PaperFromLabel step (transitionAction step) (transitionTag (locatedTransition loc)) Refl (sym tag) (classes loc)

export
0 o19EmbedLocatedTagged :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, enter, exit, last : SystemState name key value world error} ->
  (global : Transitions first last) -> (earlier : Transitions first enter) ->
  (segment : Transitions enter exit) -> (later : Transitions exit last) ->
  (exact : appendTransitions earlier (appendTransitions segment later) = global) ->
  {action : Action name key value world error} -> (local : LocatedActionOccurrence action segment) ->
  (lifted : LocatedActionOccurrence action global **
    (locatedActionOrdinal lifted = transitionCount earlier + locatedActionOrdinal local,
     transitionTag (locatedTransition lifted) = transitionTag (locatedTransition local)))
o19EmbedLocatedTagged global earlier segment later exact
  (MkLocatedActionOccurrence before afterState inside step tail labelled bodyExact) =
  (MkLocatedActionOccurrence before afterState (appendTransitions earlier inside) step (appendTransitions tail later) labelled
    (trans (appendTransitionsAssociative earlier inside (MoreTransitions step (appendTransitions tail later)))
      (trans (cong (appendTransitions earlier)
        (trans (sym (appendTransitionsAssociative inside (MoreTransitions step tail) later))
          (cong (\serial => appendTransitions serial later) bodyExact))) exact)) **
    (o19TransitionCountAppend earlier inside, Refl))

||| Rebuild a target class on a real segment by one shared LOCAL coordinate.
||| The only abstract input here is an arithmetic law about actual chain
||| sites; the rotation producer below proves it, not its public caller.
export
0 o19RelativeClasses :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, targetLast, a, b, c, d : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (label : Action name key value world error -> RuleTag -> Type) ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (sourcePrefix : Transitions first a) -> (sourcePart : Transitions a b) -> (sourceSuffix : Transitions b sourceLast) ->
  (targetPrefix : Transitions first c) -> (targetPart : Transitions c d) -> (targetSuffix : Transitions d targetLast) ->
  appendTransitions sourcePrefix (appendTransitions sourcePart sourceSuffix) = source ->
  appendTransitions targetPrefix (appendTransitions targetPart targetSuffix) = target ->
  transitionCount targetPart = transitionCount sourcePart ->
  ((index : Nat) -> LT index (transitionCount targetPart) ->
    o19SitesPull (o19CrossingSites chain) (transitionCount targetPrefix + index) = transitionCount sourcePrefix + index) ->
  O19LocalLabels label sourcePart -> O19LocalLabels label targetPart
o19RelativeClasses {source} {target} label chain sourcePrefix sourcePart sourceSuffix targetPrefix targetPart targetSuffix
  sourceExact targetExact count positions classes {action} atTarget =
  case o19SelectOrdinal sourcePart (locatedActionOrdinal atTarget)
    (replace {p = LT (locatedActionOrdinal atTarget)} count (o19LocatedOrdinalBound atTarget)) of
    MkO19OccurrenceAt originalAction atSource sameOrdinal =>
      case o19EmbedLocatedTagged source sourcePrefix sourcePart sourceSuffix sourceExact atSource of
        (sourceHit ** (sourceOrdinal, sourceTag)) =>
          case o19EmbedLocatedTagged target targetPrefix targetPart targetSuffix targetExact atTarget of
            (targetHit ** (targetOrdinal, targetTag)) =>
              finish atSource sourceHit targetHit sourceTag targetTag
                (trans (o19FiniteSiteOrigin chain targetHit)
                  (trans (cong (o19SitesPull (o19CrossingSites chain)) targetOrdinal)
                    (trans (positions (locatedActionOrdinal atTarget) (o19LocatedOrdinalBound atTarget))
                      (sym (trans sourceOrdinal (cong (transitionCount sourcePrefix +) sameOrdinal))))))
  where
    0 finish : {originalAction : Action name key value world error} ->
      (atSource : LocatedActionOccurrence originalAction sourcePart) ->
      (sourceHit : LocatedActionOccurrence originalAction source) ->
      (targetHit : LocatedActionOccurrence action target) ->
      transitionTag (locatedTransition sourceHit) = transitionTag (locatedTransition atSource) ->
      transitionTag (locatedTransition targetHit) = transitionTag (locatedTransition atTarget) ->
      locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit) = locatedActionOrdinal sourceHit ->
      label action (transitionTag (locatedTransition atTarget))
    finish atSource sourceHit targetHit sourceTag targetTag ordinal =
      case o19SamePhysicalLabels
        (replace {p = \n => O19PhysicalAt (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit)) n source}
          ordinal (o19LocatedPhysical (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit)))
        (o19LocatedPhysical sourceHit) of
          (actions, tags, _) =>
            replace {p = label action}
              (trans (sym sourceTag) (trans (sym tags) (trans
                (replayActionTagPreserved (finiteDerivationOccurrenceCorrespondence chain) targetHit) targetTag)))
              (replace {p = \a => label a (transitionTag (locatedTransition atSource))}
                (trans (sym (locatedAction sourceHit)) (trans (sym actions)
                  (locatedAction (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) targetHit))))
                (classes atSource))

public export
record O19ExpandedRow
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {first, sourceLast, before, rightBefore, rightAfter : SystemState name key value world error}
  (source : Transitions first sourceLast) (earlier : Transitions first before)
  (left : Transitions before rightBefore) (right : Transition rightBefore rightAfter) (later : Transitions rightAfter sourceLast) where
  constructor MkO19ExpandedRow
  expandedRow : O19WordRow name key world error value protocol nameEq keyEq source earlier left right later
  0 expandedRowSites : o19CrossingSites (cursorDerivation (mixedRowCursor (wordRow expandedRow))) =
    o19RowSites (transitionCount earlier) (transitionCount left)

export
0 o19CertifiedOrdinaryRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, originalFinal, sourceFinal, before, rightBefore, rightAfter : SystemState name key value world error} ->
  (original : Transitions initial originalFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder original) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap original blocks premises) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (source : Transitions initial sourceFinal) ->
  (prior : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq original source) ->
  (earlier : Transitions initial before) -> (spine : Transitions before rightBefore) ->
  (right : Transition rightBefore rightAfter) -> (later : Transitions rightAfter sourceFinal) ->
  (decomposition : appendTransitions earlier (appendTransitions spine (MoreTransitions right later)) = source) ->
  (currentPremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (currentUnique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (kind : Either (PaperActivationStep right) (PaperOrchestrationStep right)) ->
  (0 classes : {first, last : SystemState name key value world error} ->
    (step : Transition first last) -> OccursIn step spine ->
    O19SourcePairObservation name key world error value (actorLeft swap) (actorRight swap) step right) ->
  O19ExpandedRow name key world error value protocol nameEq keyEq source earlier spine right later
o19CertifiedOrdinaryRow nameEq keyEq protocol swap original blocks premises safety unique source prior earlier spine right later
  decomposition currentPremises currentUnique kind classes =
  MkO19ExpandedRow
    (o19BubbleWordRow nameEq keyEq protocol swap original blocks premises safety unique source prior earlier spine right later
      decomposition currentPremises currentUnique kind classes)
    (o19BubbleWordRowSites nameEq keyEq protocol swap original blocks premises safety unique source prior earlier spine right later
      decomposition currentPremises currentUnique kind classes)

export
0 o19ChildLicensorSeparation :
  {name : Type} -> {leftOwner, rightOwner, actualLeft, licensor : name} ->
  Not (leftOwner = rightOwner) -> actualLeft = leftOwner -> ChildOf rightOwner = ChildOf licensor ->
  Not (actualLeft = licensor)
o19ChildLicensorSeparation distinct leftOwned Refl equal = distinct (trans (sym leftOwned) equal)

export
0 o19DispatchExpandedRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, originalLast, before, rightBefore, rightAfter : SystemState name key value world error} ->
  (original : Transitions first originalLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder original) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap original blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (current : O19ReachedCursor name key world error value protocol nameEq keyEq original) ->
  (earlier : Transitions first before) -> (left : Transitions before rightBefore) ->
  (right : Transition rightBefore rightAfter) -> (later : Transitions rightAfter (cursorFinal current)) ->
  (exact : appendTransitions earlier (appendTransitions left (MoreTransitions right later)) = cursorTrace current) ->
  (owned : O19OwnedPaperActivations (actorLeft swap) left) ->
  (action : Action name key value world error) -> (tag : RuleTag) -> transitionAction right = action -> transitionTag right = tag ->
  O19ExpandedRightLabel (actorLeft swap) (actorRight swap) action tag ->
  O19ExpandedRow name key world error value protocol nameEq keyEq (cursorTrace current) earlier left right later
o19DispatchExpandedRow nameEq keyEq protocol swap original blocks bundle safety unique current earlier left right later exact owned action tag labelled tagged
  (ExpandedPaperLabel paper) =
    case o19PaperFromLabel right action tag labelled tagged paper of
      (activation, rightOwned) =>
        o19CertifiedOrdinaryRow nameEq keyEq protocol swap original blocks bundle safety unique
          (cursorTrace current) (cursorDerivation current) earlier left right later exact (cursorBundle current) (cursorUnique current)
          (Left activation) (\step, member => case owned step member of
            (leftActivation, leftOwned) => SourceAA leftActivation activation leftOwned rightOwned)
o19DispatchExpandedRow nameEq keyEq protocol swap original blocks bundle safety unique current earlier left right later exact owned _ _ labelled tagged
  (ExpandedChildLabel child component distinct) =
    o19CertifiedOrdinaryRow nameEq keyEq protocol swap original blocks bundle safety unique
      (cursorTrace current) (cursorDerivation current) earlier left right later exact (cursorBundle current) (cursorUnique current)
      (Right (PaperInsertStep labelled)) (\step, member => case owned step member of
        (activation, leftOwned) => SourceAO child component labelled activation
          (\same => distinct (trans same leftOwned))
          (\licensor, parent => o19ChildLicensorSeparation (actorDistinct swap) leftOwned parent))
o19DispatchExpandedRow nameEq keyEq protocol swap original blocks bundle safety unique current earlier left right later exact owned action tag labelled tagged
  (ExpandedControlLabel controlled control distinct) =
    case o19ControlRowSourceFiber nameEq keyEq protocol (cursorTrace current) earlier left right later exact (cursorBundle current) controlled control labelled of
      (fiber ** found) => finish fiber (o19BubbleControlWordRow nameEq keyEq protocol (cursorTrace current) earlier left right later exact
        (cursorBundle current) (cursorUnique current) (actorLeft swap) controlled control labelled fiber found owned distinct)
  where
    0 finish : (fiber : Fiber name key value world error) ->
      O19ControlWordRow name key world error value protocol nameEq keyEq (cursorTrace current) earlier left right later controlled fiber ->
      O19ExpandedRow name key world error value protocol nameEq keyEq (cursorTrace current) earlier left right later
    finish fiber row = MkO19ExpandedRow (controlWord row) (controlRowSites row)

||| Internal induction state, not a premise of the selected-block entry.
||| Every field except the three UI-independent label classes describes an
||| actual source cut; the next value is built by the row producer.
public export
record O19ExpandedBand
  (name, key, world, error : Type) (value : key -> Type) (leftActor, rightActor : name)
  {first, before, last : SystemState name key value world error}
  (source : Transitions first last) (earlier : Transitions first before)
  (leftWord, rightWord, suffixWord : List (Action name key value world error)) where
  constructor MkO19ExpandedBand
  bandRightBefore : SystemState name key value world error
  bandRightAfter : SystemState name key value world error
  bandLeft : Transitions before bandRightBefore
  bandRight : Transitions bandRightBefore bandRightAfter
  bandSuffix : Transitions bandRightAfter last
  0 bandExact : appendTransitions earlier (appendTransitions bandLeft (appendTransitions bandRight bandSuffix)) = source
  0 bandLeftWord : o19ActionWord bandLeft = leftWord
  0 bandRightWord : o19ActionWord bandRight = rightWord
  0 bandSuffixWord : o19ActionWord bandSuffix = suffixWord
  0 bandLeftClass : O19LocalLabels (O19OwnedPaperLabel leftActor) bandLeft
  0 bandRightClass : O19LocalLabels (O19ExpandedRightLabel leftActor rightActor) bandRight

export
0 o19PrefixThroughRightHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, before, middle, afterState, end, last : SystemState name key value world error} ->
  (earlier : Transitions first before) -> (left : Transitions before middle) ->
  (right : Transition middle afterState) -> (rest : Transitions afterState end) -> (suffix : Transitions end last) ->
  appendTransitions (appendTransitions earlier (appendTransitions left (MoreTransitions right NoTransitions)))
    (appendTransitions rest suffix) =
  appendTransitions earlier (appendTransitions left (MoreTransitions right (appendTransitions rest suffix)))
o19PrefixThroughRightHead earlier left right rest suffix =
  trans (appendTransitionsAssociative earlier (appendTransitions left (MoreTransitions right NoTransitions)) (appendTransitions rest suffix))
    (cong (appendTransitions earlier) (appendTransitionsAssociative left (MoreTransitions right NoTransitions) (appendTransitions rest suffix)))

export
0 o19PrefixThroughRightCount :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, before, middle, afterState : SystemState name key value world error} ->
  (earlier : Transitions first before) -> (left : Transitions before middle) ->
  (right : Transition middle afterState) ->
  transitionCount (appendTransitions earlier (appendTransitions left (MoreTransitions right NoTransitions))) =
    transitionCount earlier + S (transitionCount left)
o19PrefixThroughRightCount earlier left right =
  trans (o19TransitionCountAppend earlier (appendTransitions left (MoreTransitions right NoTransitions)))
    (cong (transitionCount earlier +) (trans (o19TransitionCountAppend left (MoreTransitions right NoTransitions))
      (trans (sym (plusSuccRightSucc (transitionCount left) Z)) (cong S (plusZeroRightNeutral (transitionCount left))))))

||| Cut the ACTUAL sealed row residual, then reconstruct both next-row
||| classes at their physical coordinates. This is the induction step that
||| forbids a fixed unchecked second cursor or action-value based matching.
export
0 o19BandAfterExpandedRow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, sourceLast, before, rightBefore, rightAfter, end : SystemState name key value world error} ->
  (leftOwner, rightOwner : name) ->
  (source : Transitions first sourceLast) -> (earlier : Transitions first before) ->
  (left : Transitions before rightBefore) -> (right : Transition rightBefore rightAfter) ->
  (restRight : Transitions rightAfter end) -> (suffix : Transitions end sourceLast) ->
  (exact : appendTransitions earlier (appendTransitions left (MoreTransitions right (appendTransitions restRight suffix))) = source) ->
  (leftWord, remaining, suffixWord : List (Action name key value world error)) ->
  (leftExact : o19ActionWord left = leftWord) -> (rightExact : o19ActionWord restRight = remaining) -> (suffixExact : o19ActionWord suffix = suffixWord) ->
  O19LocalLabels (O19OwnedPaperLabel leftOwner) left -> O19LocalLabels (O19ExpandedRightLabel leftOwner rightOwner) restRight ->
  (row : O19ExpandedRow name key world error value protocol nameEq keyEq source earlier left right (appendTransitions restRight suffix)) ->
  O19ExpandedBand name key world error value leftOwner rightOwner
    (cursorTrace (mixedRowCursor (wordRow (expandedRow row))))
    (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions))
    leftWord remaining suffixWord
o19BandAfterExpandedRow leftOwner rightOwner source earlier left right restRight suffix exact
  leftWord remaining suffixWord leftExact rightExact suffixExact leftClass rightClass row =
  cutRemaining (o19CutByWord leftWord (remaining ++ suffixWord) (mixedRowRest (wordRow (expandedRow row)))
    (trans (wordRowRest (expandedRow row))
      (cong2 (++) leftExact (trans (o19ActionWordAppend restRight suffix) (cong2 (++) rightExact suffixExact)))))
  where
    0 cutRemaining :
      (leftCut : O19WordCut name key world error value leftWord (remaining ++ suffixWord) (mixedRowRest (wordRow (expandedRow row)))) ->
      O19ExpandedBand name key world error value leftOwner rightOwner
        (cursorTrace (mixedRowCursor (wordRow (expandedRow row))))
        (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)) leftWord remaining suffixWord
    cutRemaining leftCut = assemble (o19CutByWord remaining suffixWord (cutSuffix leftCut) (cutRightWord leftCut))
      where
        0 assemble : (rightCut : O19WordCut name key world error value remaining suffixWord (cutSuffix leftCut)) ->
          O19ExpandedBand name key world error value leftOwner rightOwner
            (cursorTrace (mixedRowCursor (wordRow (expandedRow row))))
            (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)) leftWord remaining suffixWord
        assemble rightCut = MkO19ExpandedBand (cutMiddle leftCut) (cutMiddle rightCut) (cutPrefix leftCut) (cutPrefix rightCut) (cutSuffix rightCut)
          assembledExact (cutLeftWord leftCut) (cutLeftWord rightCut) (cutRightWord rightCut)
          (o19RelativeClasses (O19OwnedPaperLabel leftOwner) (cursorDerivation (mixedRowCursor (wordRow (expandedRow row))))
            earlier left (MoreTransitions right (appendTransitions restRight suffix))
            (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions))
            (cutPrefix leftCut) (appendTransitions (cutPrefix rightCut) (cutSuffix rightCut)) exact assembledExact leftCount
            (\index, bound => trans (cong2 o19SitesPull (expandedRowSites row)
              (trans (cong (+ index) (transitionPrefixLength earlier (mixedRowRight (wordRow (expandedRow row)))))
                (plusSuccRightSucc (transitionCount earlier) index)))
              (trans (o19RowSitesPull (transitionCount earlier) (transitionCount left) (transitionCount earlier + S index))
                (o19RowPullInside (transitionCount earlier) (transitionCount left) index (replace {p = LT index} leftCount bound)))) leftClass)
          (o19RelativeClasses (O19ExpandedRightLabel leftOwner rightOwner) (cursorDerivation (mixedRowCursor (wordRow (expandedRow row))))
            (appendTransitions earlier (appendTransitions left (MoreTransitions right NoTransitions))) restRight suffix
            (appendTransitions (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)) (cutPrefix leftCut))
            (cutPrefix rightCut) (cutSuffix rightCut)
            (trans (o19PrefixThroughRightHead earlier left right restRight suffix) exact)
            (trans (appendTransitionsAssociative (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions))
              (cutPrefix leftCut) (appendTransitions (cutPrefix rightCut) (cutSuffix rightCut))) assembledExact)
            (trans (cutLeftCount rightCut) (trans (sym (cong length rightExact)) (o19ActionWordLength restRight)))
            (\index, bound => trans (cong2 o19SitesPull (expandedRowSites row) (cong (+ index) reachedRightCount))
              (trans (o19RowSitesPull (transitionCount earlier) (transitionCount left) ((transitionCount earlier + S (transitionCount left)) + index))
                (trans (o19RowPullBeyond (transitionCount earlier) (transitionCount left) index)
                  (cong (+ index) (sym (o19PrefixThroughRightCount earlier left right)))))) rightClass)
          where
            0 leftCount : transitionCount (cutPrefix leftCut) = transitionCount left
            leftCount = trans (cutLeftCount leftCut) (trans (sym (cong length leftExact)) (o19ActionWordLength left))
            0 reachedRightCount : transitionCount (appendTransitions
              (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)) (cutPrefix leftCut)) =
              transitionCount earlier + S (transitionCount left)
            reachedRightCount = trans (o19TransitionCountAppend
                (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)) (cutPrefix leftCut))
              (trans (cong2 (+) (transitionPrefixLength earlier (mixedRowRight (wordRow (expandedRow row)))) leftCount)
                (plusSuccRightSucc (transitionCount earlier) (transitionCount left)))
            0 assembledExact : appendTransitions (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions))
              (appendTransitions (cutPrefix leftCut) (appendTransitions (cutPrefix rightCut) (cutSuffix rightCut))) =
                cursorTrace (mixedRowCursor (wordRow (expandedRow row)))
            assembledExact = trans
              (cong (appendTransitions (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)))
                (trans (cong (appendTransitions (cutPrefix leftCut)) (cutDecomposition rightCut)) (cutDecomposition leftCut)))
              (trans (appendTransitionsAssociative earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)
                (mixedRowRest (wordRow (expandedRow row)))) (mixedRowDecomposition (wordRow (expandedRow row))))

public export
record O19ExpandedColumns
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {first, sourceLast, before : SystemState name key value world error}
  (source : Transitions first sourceLast) (earlier : Transitions first before)
  (leftWord, rightWord, suffixWord : List (Action name key value world error)) where
  constructor MkO19ExpandedColumns
  expandedColumns : O19ColumnRun name key world error value protocol nameEq keyEq source earlier leftWord rightWord suffixWord
  0 expandedColumnSites : o19CrossingSites (cursorDerivation (columnCursor expandedColumns)) =
    o19ColumnSites (transitionCount earlier) (length leftWord) (length rightWord)

export
0 o19ExpandedColumnsCons :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, before, rightBefore, rightAfter : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (earlier : Transitions first before) -> (left : Transitions before rightBefore) ->
  (right : Transition rightBefore rightAfter) -> (later : Transitions rightAfter sourceLast) ->
  (leftWord : List (Action name key value world error)) -> (head : Action name key value world error) ->
  (remaining, suffixWord : List (Action name key value world error)) ->
  (row : O19ExpandedRow name key world error value protocol nameEq keyEq source earlier left right later) ->
  (width : transitionCount left = length leftWord) -> (labelled : transitionAction right = head) ->
  (smaller : O19ExpandedColumns name key world error value protocol nameEq keyEq
    (cursorTrace (mixedRowCursor (wordRow (expandedRow row))))
    (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions))
    leftWord remaining suffixWord) ->
  O19ExpandedColumns name key world error value protocol nameEq keyEq source earlier leftWord (head :: remaining) suffixWord
o19ExpandedColumnsCons source earlier left right later leftWord head remaining suffixWord row width labelled smaller =
  MkO19ExpandedColumns
    (o19ColumnPrepend source earlier left right later leftWord head remaining suffixWord (expandedRow row) width labelled (expandedColumns smaller))
    (trans (o19ColumnPrependSites source earlier left right later leftWord head remaining suffixWord (expandedRow row) width labelled (expandedColumns smaller))
      (cong2 (++) (trans (expandedRowSites row) (cong (o19RowSites (transitionCount earlier)) width))
        (trans (expandedColumnSites smaller)
          (cong (\start => o19ColumnSites start (length leftWord) (length remaining))
            (transitionPrefixLength earlier (mixedRowRight (wordRow (expandedRow row))))))))

||| Structural induction on the remaining actual right word. At each step
||| the accumulated original cursor is extended, and the next band is cut
||| from that row's OWN reached native suffix. No future guard is supplied.
export
0 o19ExpandedColumnInduction :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, originalLast, before : SystemState name key value world error} ->
  (original : Transitions first originalLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder original) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap original blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq original) ->
  (current : O19ReachedCursor name key world error value protocol nameEq keyEq original) ->
  (earlier : Transitions first before) -> (leftWord, remaining, suffixWord : List (Action name key value world error)) ->
  O19ExpandedBand name key world error value (actorLeft swap) (actorRight swap) (cursorTrace current) earlier leftWord remaining suffixWord ->
  O19ExpandedColumns name key world error value protocol nameEq keyEq (cursorTrace current) earlier leftWord remaining suffixWord
o19ExpandedColumnInduction {before} nameEq keyEq protocol swap original blocks bundle safety unique current earlier leftWord [] suffixWord
  (MkO19ExpandedBand _ _ left NoTransitions suffix exact leftExact rightExact suffixExact leftClass rightClass) =
  MkO19ExpandedColumns
    (MkO19ColumnRun (MkO19ReachedCursor (cursorFinal current) (cursorTrace current) (cursorBundle current) (cursorUnique current) FiniteAdjacentSwapDone)
      before NoTransitions (appendTransitions left suffix) exact Refl
      (trans (o19ActionWordAppend left suffix) (cong2 (++) leftExact suffixExact))
      (sym (multZeroRightZero (length leftWord)))) Refl
o19ExpandedColumnInduction nameEq keyEq protocol swap original blocks bundle safety unique current earlier leftWord [] suffixWord
  (MkO19ExpandedBand _ _ left (MoreTransitions right rest) suffix exact leftExact rightExact suffixExact leftClass rightClass) =
  void (uninhabited (cong length rightExact))
o19ExpandedColumnInduction nameEq keyEq protocol swap original blocks bundle safety unique current earlier leftWord (head :: remaining) suffixWord
  (MkO19ExpandedBand _ _ left NoTransitions suffix exact leftExact rightExact suffixExact leftClass rightClass) =
  void (uninhabited (cong length rightExact))
o19ExpandedColumnInduction nameEq keyEq protocol swap original blocks bundle safety unique current earlier leftWord (head :: remaining) suffixWord
  (MkO19ExpandedBand _ _ left (MoreTransitions right rest) suffix exact leftExact rightExact suffixExact leftClass rightClass) =
  afterRow (o19DispatchExpandedRow nameEq keyEq protocol swap original blocks bundle safety unique current earlier left right (appendTransitions rest suffix)
    exact (o19OwnedActivationsFromLabels (actorLeft swap) left leftClass) (transitionAction right) (transitionTag right) Refl Refl
    (rightClass (MkLocatedActionOccurrence _ _ NoTransitions right rest Refl Refl)))
  where
    0 remainingClass : O19LocalLabels (O19ExpandedRightLabel (actorLeft swap) (actorRight swap)) rest
    remainingClass (MkLocatedActionOccurrence localBefore localAfter localPrefix step localSuffix labelled split) =
      rightClass (MkLocatedActionOccurrence localBefore localAfter (MoreTransitions right localPrefix) step localSuffix labelled (cong (MoreTransitions right) split))
    0 afterRow : (row : O19ExpandedRow name key world error value protocol nameEq keyEq (cursorTrace current) earlier left right (appendTransitions rest suffix)) ->
      O19ExpandedColumns name key world error value protocol nameEq keyEq (cursorTrace current) earlier leftWord (head :: remaining) suffixWord
    afterRow row = o19ExpandedColumnsCons (cursorTrace current) earlier left right (appendTransitions rest suffix) leftWord head remaining suffixWord row
      (trans (sym (o19ActionWordLength left)) (cong length leftExact)) (fst (consInjective rightExact))
      (o19ExpandedColumnInduction nameEq keyEq protocol swap original blocks bundle safety unique
        (MkO19ReachedCursor (cursorFinal (mixedRowCursor (wordRow (expandedRow row)))) (cursorTrace (mixedRowCursor (wordRow (expandedRow row))))
          (cursorBundle (mixedRowCursor (wordRow (expandedRow row)))) (cursorUnique (mixedRowCursor (wordRow (expandedRow row))))
          (o19AppendFinite (cursorDerivation current) (cursorDerivation (mixedRowCursor (wordRow (expandedRow row))))))
        (appendTransitions earlier (MoreTransitions (mixedRowRight (wordRow (expandedRow row))) NoTransitions)) leftWord remaining suffixWord
        (o19BandAfterExpandedRow (actorLeft swap) (actorRight swap) (cursorTrace current) earlier left right rest suffix exact
          leftWord remaining suffixWord leftExact (snd (consInjective rightExact)) suffixExact leftClass remainingClass row))

export
0 o19ExpandedAdjacency :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast, before, leftEnd, rightBefore, rightEnd : SystemState name key value world error} ->
  (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  (earlier : Transitions first before) -> (left : Transitions before leftEnd) ->
  (gap : Transitions leftEnd rightBefore) -> (right : Transitions rightBefore rightEnd) -> (later : Transitions rightEnd sourceLast) ->
  (appendTransitions earlier (appendTransitions left (appendTransitions gap (appendTransitions right later))) = source) ->
  transitionCount gap = 0 ->
  O19LocalLabels (O19OwnedPaperLabel (actorLeft swap)) left ->
  O19LocalLabels (O19ExpandedRightLabel (actorLeft swap) (actorRight swap)) right ->
  O19ExpandedColumns name key world error value protocol nameEq keyEq source earlier (o19ActionWord left) (o19ActionWord right) (o19ActionWord later)
o19ExpandedAdjacency {leftEnd} {rightEnd} nameEq keyEq protocol swap source blocks bundle safety unique earlier left NoTransitions right later exact adjacent leftClass rightClass =
  o19ExpandedColumnInduction nameEq keyEq protocol swap source blocks bundle safety unique
    (o19InitialCursor nameEq keyEq protocol source bundle unique) earlier
    (o19ActionWord left) (o19ActionWord right) (o19ActionWord later)
    (MkO19ExpandedBand leftEnd rightEnd left right later exact Refl Refl Refl leftClass rightClass)
o19ExpandedAdjacency nameEq keyEq protocol swap source blocks bundle safety unique earlier left (MoreTransitions step rest) right later exact adjacent leftClass rightClass =
  void (uninhabited adjacent)

||| Both COMPLETE selected episode words, including their checked openings.
||| The only additional premises are original-position, local label shapes.
||| In particular there is NO LegacyActorOnly premise on the right body.
export
0 o19ExpandedSelectedColumns :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, sourceLast : SystemState name key value world error} -> (source : Transitions first sourceLast) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  (unique : UniqueRawNameInsertions name key world error value nameEq keyEq source) ->
  O19LocalLabels (O19OwnedPaperLabel (actorLeft swap)) (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) ->
  O19LocalLabels (O19ExpandedRightLabel (actorLeft swap) (actorRight swap)) (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))) ->
  O19ExpandedColumns name key world error value protocol nameEq keyEq source
    (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))))
    (o19ActionWord (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
    (o19ActionWord (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety))))
o19ExpandedSelectedColumns nameEq keyEq protocol swap source blocks bundle safety unique leftClass rightClass =
  o19ExpandedAdjacency nameEq keyEq protocol swap source blocks bundle safety unique
    (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (actorBlockTrace (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (betweenBlocks (safetyBlocksOrdered safety))
    (actorBlockTrace (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
    (traceAfterBlock (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)))
    (o19ActualBlockSpines (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))
      (decomposedBlock blocks (actorRight swap) (safetyRightInOrder safety)) (safetyBlocksOrdered safety))
    (safetyBlocksAdjacent safety) leftClass rightClass
