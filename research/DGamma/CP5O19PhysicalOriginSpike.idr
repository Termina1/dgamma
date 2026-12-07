module DGamma.CP5O19PhysicalOriginSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianLengthSpike
import DGamma.CP5O19OrdinalPlanSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19SanctionedOpeningGuardSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import Data.List
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Indexed by a NATURAL position, not merely the transition value. Distinct
||| repeats on the same loop in a native trace have different indices.
public export
data O19PhysicalAt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, before, afterState : SystemState name key value world error} ->
  (step : Transition before afterState) -> Nat -> Transitions first last -> Type where
  PhysicalHead :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {before, afterState, last : SystemState name key value world error} ->
    {step : Transition before afterState} -> {tail : Transitions afterState last} ->
    O19PhysicalAt step Z (MoreTransitions step tail)
  PhysicalTail :
    {name, key, world, error : Type} -> {value : key -> Type} ->
    {first, middle, last, before, afterState : SystemState name key value world error} ->
    {head : Transition first middle} -> {tail : Transitions middle last} ->
    {step : Transition before afterState} -> {ordinal : Nat} ->
    O19PhysicalAt step ordinal tail -> O19PhysicalAt step (S ordinal) (MoreTransitions head tail)

export
0 o19PhysicalForPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, before, afterState : SystemState name key value world error} ->
  (earlier : Transitions first before) -> (step : Transition before afterState) -> (later : Transitions afterState last) ->
  O19PhysicalAt step (transitionCount earlier) (appendTransitions earlier (MoreTransitions step later))
o19PhysicalForPrefix NoTransitions step later = PhysicalHead
o19PhysicalForPrefix (MoreTransitions head rest) step later = PhysicalTail (o19PhysicalForPrefix rest step later)

export
0 o19LocatedPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {action : Action name key value world error} ->
  (location : LocatedActionOccurrence action trace) ->
  O19PhysicalAt (locatedTransition location) (locatedActionOrdinal location) trace
o19LocatedPhysical (MkLocatedActionOccurrence _ _ earlier step later labelled exact) =
  replace {p = O19PhysicalAt step (transitionCount earlier)} exact (o19PhysicalForPrefix earlier step later)

export
0 o19SamePhysicalMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, a, b, c, d, x, y : SystemState name key value world error} ->
  {global : Transitions first last} -> {part : Transitions x y} -> {ordinal : Nat} ->
  {left : Transition a b} -> {right : Transition c d} ->
  O19PhysicalAt left ordinal global -> O19PhysicalAt right ordinal global ->
  OccursIn right part -> OccursIn left part
o19SamePhysicalMember PhysicalHead PhysicalHead member = member
o19SamePhysicalMember (PhysicalTail left) (PhysicalTail right) member = o19SamePhysicalMember left right member

||| Select an ordinal in a real trace, retaining its exact split. No action
||| is given (and in particular there is no value-based search).
public export
record O19OccurrenceAt
  (name, key, world, error : Type) (value : key -> Type)
  {first, last : SystemState name key value world error}
  (trace : Transitions first last) (position : Nat) where
  constructor MkO19OccurrenceAt
  atAction : Action name key value world error
  atLocation : LocatedActionOccurrence atAction trace
  0 atOrdinal : locatedActionOrdinal atLocation = position

export
0 o19SelectOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> (position : Nat) -> LT position (transitionCount trace) ->
  O19OccurrenceAt name key world error value trace position
o19SelectOrdinal NoTransitions _ bound = void (uninhabited bound)
o19SelectOrdinal (MoreTransitions step rest) Z bound =
  MkO19OccurrenceAt (transitionAction step) (MkLocatedActionOccurrence _ _ NoTransitions step rest Refl Refl) Refl
o19SelectOrdinal (MoreTransitions head rest) (S position) (LTESucc bound) =
  case o19SelectOrdinal rest position bound of
    MkO19OccurrenceAt action (MkLocatedActionOccurrence before afterState earlier step later labelled exact) index =>
      MkO19OccurrenceAt action
        (MkLocatedActionOccurrence before afterState (MoreTransitions head earlier) step later labelled (cong (MoreTransitions head) exact))
        (cong S index)

export
0 o19LocatedMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {action : Action name key value world error} ->
  (occurrence : LocatedActionOccurrence action trace) -> OccursIn (locatedTransition occurrence) trace
o19LocatedMember occurrence = fromPhysical (o19LocatedPhysical occurrence)
  where
    0 fromPhysical : {start, end, before, afterState : SystemState name key value world error} ->
      {whole : Transitions start end} -> {step : Transition before afterState} -> {position : Nat} ->
      O19PhysicalAt step position whole -> OccursIn step whole
    fromPhysical PhysicalHead = OccursHere
    fromPhysical (PhysicalTail there) = OccursLater (fromPhysical there)

||| Lift a selected local position through EXACT surrounding prefix/suffix.
||| The + coordinate is produced by trace append count, not supplied.
export
0 o19EmbedLocalOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, enter, exit, last : SystemState name key value world error} ->
  (global : Transitions first last) -> (earlier : Transitions first enter) ->
  (body : Transitions enter exit) -> (later : Transitions exit last) ->
  appendTransitions earlier (appendTransitions body later) = global ->
  (position : Nat) -> O19OccurrenceAt name key world error value body position ->
  O19OccurrenceAt name key world error value global (transitionCount earlier + position)
o19EmbedLocalOrdinal global earlier body later exact position
  (MkO19OccurrenceAt action (MkLocatedActionOccurrence before afterState inside step tail labelled bodyExact) index) =
  MkO19OccurrenceAt action
    (MkLocatedActionOccurrence before afterState (appendTransitions earlier inside) step (appendTransitions tail later) labelled
      (trans (appendTransitionsAssociative earlier inside (MoreTransitions step (appendTransitions tail later)))
        (trans (cong (appendTransitions earlier)
          (trans (sym (appendTransitionsAssociative inside (MoreTransitions step tail) later))
            (cong (\segment => appendTransitions segment later) bodyExact))) exact)))
    (trans (o19TransitionCountAppend earlier inside) (cong (transitionCount earlier +) index))

export
0 o19EmbeddedLocalMember :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, enter, exit, last : SystemState name key value world error} ->
  (global : Transitions first last) -> (earlier : Transitions first enter) ->
  (body : Transitions enter exit) -> (later : Transitions exit last) ->
  (exact : appendTransitions earlier (appendTransitions body later) = global) ->
  (position : Nat) -> (local : O19OccurrenceAt name key world error value body position) ->
  OccursIn (locatedTransition (atLocation (o19EmbedLocalOrdinal global earlier body later exact position local))) body
o19EmbeddedLocalMember global earlier body later exact position
  (MkO19OccurrenceAt action location@(MkLocatedActionOccurrence _ _ _ _ _ _ _) index) = o19LocatedMember location

||| Includes coordinate zero at the checked opening, then every core and
||| attached-bundle transition without reclassifying the production body.
export
0 o19SelectBlockOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {global : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor global) ->
  (position : Nat) -> LT position (transitionCount (actorBlockTrace block)) ->
  O19OccurrenceAt name key world error value global (transitionCount (traceBeforeBlock block) + position)
o19SelectBlockOrdinal {global} block position bound =
  o19EmbedLocalOrdinal global (traceBeforeBlock block) (actorBlockTrace block) (traceAfterBlock block)
    (blockDecomposition block) position (o19SelectOrdinal (actorBlockTrace block) position bound)

export
0 o19SwapPointBound :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, before, middle, afterState, last : SystemState name key value world error} ->
  (source : Transitions first last) -> (earlier : Transitions first before) ->
  (left : Transition before middle) -> (right : Transition middle afterState) -> (later : Transitions afterState last) ->
  appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = source ->
  LT (S (transitionCount earlier)) (transitionCount source)
o19SwapPointBound source earlier left right later exact =
  replace {p = LTE (S (S (transitionCount earlier)))}
    (trans (plusSuccRightSucc (transitionCount earlier) (S (transitionCount later)))
      (trans (sym (o19TransitionCountAppend earlier (MoreTransitions left (MoreTransitions right later)))) (cong transitionCount exact)))
    (LTESucc (replace {p = LTE (S (transitionCount earlier))}
      (plusSuccRightSucc (transitionCount earlier) (transitionCount later)) (LTESucc (lteAddRight (transitionCount earlier)))))

export
0 o19TransposeBound : {point, index, image, size : Nat} ->
  AdjacentSwapOrdinalRelation point index image ->
  LT (S point) size -> LT index size -> LT image size
o19TransposeBound (AdjacentPrefixOrdinal _) pair bound = bound
o19TransposeBound AdjacentMovedRightOrdinal pair bound = pair
o19TransposeBound AdjacentMovedLeftOrdinal (LTESucc pair) bound = LTESucc (lteSuccLeft pair)
o19TransposeBound (AdjacentSuffixOrdinal _) pair bound = bound

public export
record O19ForwardPhysicalHit
  (name, key, world, error : Type) (value : key -> Type)
  {first, sourceLast, targetLast : SystemState name key value world error}
  {source : Transitions first sourceLast} {target : Transitions first targetLast}
  (map : ActionRegistrationReplayCorrespondence name key world error value source target)
  (sourceOrdinal : Nat) where
  constructor MkO19ForwardPhysicalHit
  forwardOrdinal : Nat
  forwardOccurrence : O19OccurrenceAt name key world error value target forwardOrdinal
  0 forwardOrigin : locatedActionOrdinal (replayActionOrigin map (atLocation forwardOccurrence)) = sourceOrdinal

export
0 o19ForwardAdjacentPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, before, middle, afterState, sourceLast : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> (earlier : Transitions first before) ->
  (left : Transition before middle) -> (right : Transition middle afterState) -> (later : Transitions afterState sourceLast) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq source earlier left right later diamond) ->
  (index : Nat) -> LT index (transitionCount source) ->
  O19ForwardPhysicalHit name key world error value (swappedOccurrenceCorrespondence result) index
o19ForwardAdjacentPhysical source earlier left right later diamond result index bound =
  case adjacentSwapOrdinalExhaustive (transitionCount earlier) index of
    (image ** transposition) => atImage image transposition
      (o19SelectOrdinal (swappedTrace result) image
        (replace {p = LT image} (sym (o19AdjacentResultCount source earlier left right later diamond result))
          (o19TransposeBound transposition
            (o19SwapPointBound source earlier left right later (originalDecomposition result)) bound)))
  where
    0 atImage : (image : Nat) -> AdjacentSwapOrdinalRelation (transitionCount earlier) index image ->
      (hit : O19OccurrenceAt name key world error value (swappedTrace result) image) ->
      O19ForwardPhysicalHit name key world error value (swappedOccurrenceCorrespondence result) index
    atImage image relation hit = MkO19ForwardPhysicalHit image hit
      (trans (o19AdjacentSourceOrdinalExact (transitionCount earlier) (locatedActionOrdinal (atLocation hit))
        (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence result) (atLocation hit)))
        (operationalOrdinalRelation (swappedOccurrenceFold result) (atLocation hit)))
        (trans (cong (\position => fst (adjacentSwapOrdinalExhaustive (transitionCount earlier) position)) (atOrdinal hit))
          (sym (o19AdjacentSourceOrdinalExact (transitionCount earlier) image index (o19AdjacentOrdinalSymmetric relation)))))

||| Follow any selected source position through the producer-owned finite
||| history. The same sealed chain computes the location and proves that its
||| all-action origin is the selected absolute position.
export
0 o19ForwardFinitePhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (index : Nat) -> LT index (transitionCount source) ->
  O19ForwardPhysicalHit name key world error value (finiteDerivationOccurrenceCorrespondence chain) index
o19ForwardFinitePhysical {source} FiniteAdjacentSwapDone index bound =
  construct (o19SelectOrdinal source index bound)
  where
    0 construct : (loc : O19OccurrenceAt name key world error value source index) ->
      O19ForwardPhysicalHit name key world error value (identityActionRegistrationReplayCorrespondence source) index
    construct loc = MkO19ForwardPhysicalHit index loc (atOrdinal loc)
o19ForwardFinitePhysical
  (FiniteAdjacentSwapStep source earlier left right later orientation diamond result target tail) index bound =
  case o19ForwardAdjacentPhysical source earlier left right later diamond result index bound of
    MkO19ForwardPhysicalHit image hit exact =>
      finish image hit exact (o19ForwardFinitePhysical tail image
        (replace {p = \n => LT n (transitionCount (swappedTrace result))} (atOrdinal hit)
          (o19LocatedOrdinalBound (atLocation hit))))
  where
    0 finish : (image : Nat) ->
      (previous : O19OccurrenceAt name key world error value (swappedTrace result) image) ->
      (locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence result) (atLocation previous)) = index) ->
      (rest : O19ForwardPhysicalHit name key world error value (finiteDerivationOccurrenceCorrespondence tail) image) ->
      O19ForwardPhysicalHit name key world error value
        (composeActionRegistrationReplayCorrespondence (swappedOccurrenceCorrespondence result) (finiteDerivationOccurrenceCorrespondence tail)) index
    finish image previous exact rest = MkO19ForwardPhysicalHit (forwardOrdinal rest) (forwardOccurrence rest)
      (trans (o19AdjacentSourceOrdinalExact (transitionCount earlier)
        (locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) (atLocation (forwardOccurrence rest)))) _
        (operationalOrdinalRelation (swappedOccurrenceFold result)
          (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) (atLocation (forwardOccurrence rest)))))
        (trans (cong (\n => fst (adjacentSwapOrdinalExhaustive (transitionCount earlier) n))
          (trans (forwardOrigin rest) (sym (atOrdinal previous))))
          (trans (sym (o19AdjacentSourceOrdinalExact (transitionCount earlier) (locatedActionOrdinal (atLocation previous)) _
            (operationalOrdinalRelation (swappedOccurrenceFold result) (atLocation previous)))) exact)))

public export
record O19ForwardLocalHit
  (name, key, world, error : Type) (value : key -> Type)
  {first, sourceLast, targetLast, enter, exit : SystemState name key value world error}
  {source : Transitions first sourceLast} {target : Transitions first targetLast}
  (map : ActionRegistrationReplayCorrespondence name key world error value source target)
  (segment : Transitions enter exit) (absolute : Nat) where
  constructor MkO19ForwardLocalHit
  physicalHit : O19ForwardPhysicalHit name key world error value map absolute
  0 physicalOriginInSegment : OccursIn (locatedTransition
    (replayActionOrigin map (atLocation (forwardOccurrence physicalHit)))) segment

export
0 o19ForwardLocalPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, enter, exit, sourceLast, targetLast : SystemState name key value world error} ->
  (source : Transitions first sourceLast) -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (earlier : Transitions first enter) -> (segment : Transitions enter exit) -> (later : Transitions exit sourceLast) ->
  (exact : appendTransitions earlier (appendTransitions segment later) = source) ->
  (index : Nat) -> LT index (transitionCount segment) ->
  O19ForwardLocalHit name key world error value (finiteDerivationOccurrenceCorrespondence chain)
    segment (transitionCount earlier + index)
o19ForwardLocalPhysical source chain earlier segment later exact index bound =
  selected (o19SelectOrdinal segment index bound)
  where
    0 selected : (local : O19OccurrenceAt name key world error value segment index) ->
      O19ForwardLocalHit name key world error value (finiteDerivationOccurrenceCorrespondence chain) segment (transitionCount earlier + index)
    selected local = produce (o19EmbedLocalOrdinal source earlier segment later exact index local)
      (o19EmbeddedLocalMember source earlier segment later exact index local)
      where
        0 produce : (origin : O19OccurrenceAt name key world error value source (transitionCount earlier + index)) ->
          OccursIn (locatedTransition (atLocation origin)) segment ->
          O19ForwardLocalHit name key world error value (finiteDerivationOccurrenceCorrespondence chain) segment (transitionCount earlier + index)
        produce origin member = finish (o19ForwardFinitePhysical chain (transitionCount earlier + index)
          (replace {p = \pos => LT pos (transitionCount source)} (atOrdinal origin) (o19LocatedOrdinalBound (atLocation origin))))
          where
            0 finish : (hit : O19ForwardPhysicalHit name key world error value (finiteDerivationOccurrenceCorrespondence chain) (transitionCount earlier + index)) ->
              O19ForwardLocalHit name key world error value (finiteDerivationOccurrenceCorrespondence chain) segment (transitionCount earlier + index)
            finish hit = MkO19ForwardLocalHit hit
              (o19SamePhysicalMember
                (replace {p = \pos => O19PhysicalAt (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain)
                  (atLocation (forwardOccurrence hit)))) pos source} (forwardOrigin hit)
                  (o19LocatedPhysical (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (atLocation (forwardOccurrence hit)))))
                (replace {p = \pos => O19PhysicalAt (locatedTransition (atLocation origin)) pos source} (atOrdinal origin) (o19LocatedPhysical (atLocation origin))) member)

export
0 o19ForwardBlockPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} -> {actor : name} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor source) ->
  (index : Nat) -> LT index (transitionCount (actorBlockTrace block)) ->
  O19ForwardLocalHit name key world error value (finiteDerivationOccurrenceCorrespondence chain)
    (actorBlockTrace block) (transitionCount (traceBeforeBlock block) + index)
o19ForwardBlockPhysical {source} chain block index bound =
  o19ForwardLocalPhysical source chain (traceBeforeBlock block) (actorBlockTrace block) (traceAfterBlock block)
    (blockDecomposition block) index bound

||| K19 operates on the original residual body (opening excluded). Starting
||| at its real prefix still gives block start + S body coordinate.
export
0 o19ForwardBodyPhysical :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} -> {actor : name} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor source) ->
  (index : Nat) -> LT index (transitionCount (blockBody block)) ->
  O19ForwardLocalHit name key world error value (finiteDerivationOccurrenceCorrespondence chain)
    (blockBody block) (transitionCount (traceBeforeBlock block) + S index)
o19ForwardBodyPhysical {source} chain block index bound =
  replace {p = O19ForwardLocalHit name key world error value (finiteDerivationOccurrenceCorrespondence chain) (blockBody block)}
    (trans (cong (+ index) (transitionPrefixLength (traceBeforeBlock block) (beginTransition (blockOpening block))))
      (plusSuccRightSucc (transitionCount (traceBeforeBlock block)) index))
    (o19ForwardLocalPhysical source chain (prefixToBlockOpening block) (blockBody block) (traceAfterBlock block)
      (trans (appendTransitionsAssociative (traceBeforeBlock block) (MoreTransitions (beginTransition (blockOpening block)) NoTransitions)
        (appendTransitions (blockBody block) (traceAfterBlock block))) (blockDecomposition block)) index bound)

||| At an actual selected ORIGINAL body coordinate, produce its current
||| occurrence and invoke R209 K19 on its authenticated same-position origin.
||| No caller-provided OccursIn or correspondence equation appears here.
export
0 o19SanctionedControlFromCoordinate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {first, last : SystemState name key value world error} -> (source : Transitions first last) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (current : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (coordinate : Nat) -> LT coordinate (transitionCount (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) ->
  (hit : O19ForwardLocalHit name key world error value (finiteDerivationOccurrenceCorrespondence (cursorDerivation current))
    (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
    (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) + S coordinate) **
    ({controlled : name} -> O19LocalControl controlled (atAction (forwardOccurrence (physicalHit hit))) -> Not (controlled = actorRight swap)))
o19SanctionedControlFromCoordinate nameEq keyEq protocol swap source blocks bundle safety unique current coordinate bound =
  consume (o19ForwardBodyPhysical (cursorDerivation current) (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) coordinate bound)
  where
    0 consume : (hit : O19ForwardLocalHit name key world error value (finiteDerivationOccurrenceCorrespondence (cursorDerivation current))
      (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
      (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) + S coordinate)) ->
      (chosen : O19ForwardLocalHit name key world error value (finiteDerivationOccurrenceCorrespondence (cursorDerivation current))
        (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))
        (transitionCount (traceBeforeBlock (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety))) + S coordinate) **
        ({controlled : name} -> O19LocalControl controlled (atAction (forwardOccurrence (physicalHit chosen))) -> Not (controlled = actorRight swap)))
    consume hit = (hit ** (\control =>
      o19SanctionedControlNotRightOwnerAtOrigin nameEq keyEq protocol swap source blocks bundle safety unique current
        (atLocation (forwardOccurrence (physicalHit hit))) (physicalOriginInSegment hit) control))

||| Equality of the physical index implies identical node labels. The
||| converse is deliberately absent; equal values may still be distinct hits.
export
0 o19SamePhysicalLabels :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last, a, b, c, d : SystemState name key value world error} ->
  {global : Transitions first last} -> {ordinal : Nat} ->
  {left : Transition a b} -> {right : Transition c d} ->
  O19PhysicalAt left ordinal global -> O19PhysicalAt right ordinal global ->
  (transitionAction left = transitionAction right, transitionTag left = transitionTag right,
   transitionActor left = transitionActor right)
o19SamePhysicalLabels PhysicalHead PhysicalHead = (Refl, Refl, Refl)
o19SamePhysicalLabels (PhysicalTail left) (PhysicalTail right) = o19SamePhysicalLabels left right

||| The authentic generated-birth stamp uses the specialized origin of the
||| SAME finite chain. All-action coherence is essential; there is no such
||| inference here for an arbitrary external-root correspondence.
export
0 o19PhysicalGeneratedStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {child, parent : name} -> {component : Component key value world error} ->
  (birth : LocatedGeneratedRegistration child parent component target) ->
  (absolute : Nat) ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain)
    (generatedRegistrationActionOccurrence birth)) = absolute ->
  generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
    (MkRegistrationGeneration child absolute) = registrationGeneration birth
o19PhysicalGeneratedStamp {child} chain birth absolute exact =
  replace {p = \ordinal => generationForward (replayGenerationRenaming (finiteDerivationOccurrenceCorrespondence chain))
    (MkRegistrationGeneration child ordinal) = registrationGeneration birth}
    (trans (cong locatedActionOrdinal (replayGeneratedActionOriginCoherent (finiteDerivationOccurrenceCorrespondence chain) birth)) exact)
    (replayGeneratedOrdinalPreserved (finiteDerivationOccurrenceCorrespondence chain) birth)

export
0 o19FiniteOriginCongruent :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {a, b : Action name key value world error} ->
  (left : LocatedActionOccurrence a target) -> (right : LocatedActionOccurrence b target) ->
  locatedActionOrdinal left = locatedActionOrdinal right ->
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) left) =
  locatedActionOrdinal (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) right)
o19FiniteOriginCongruent FiniteAdjacentSwapDone left right exact = exact
o19FiniteOriginCongruent (FiniteAdjacentSwapStep source earlier one two later orientation diamond result target tail) left right exact =
  sameAtNode (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) left)
    (replayActionOrigin (finiteDerivationOccurrenceCorrespondence tail) right) (o19FiniteOriginCongruent tail left right exact)
  where
    0 sameAtNode : {a1, a2 : Action name key value world error} ->
      (x : LocatedActionOccurrence a1 (swappedTrace result)) -> (y : LocatedActionOccurrence a2 (swappedTrace result)) ->
      locatedActionOrdinal x = locatedActionOrdinal y ->
      locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence result) x) =
      locatedActionOrdinal (replayActionOrigin (swappedOccurrenceCorrespondence result) y)
    sameAtNode x y ordinal = trans
      (o19AdjacentSourceOrdinalExact (transitionCount earlier) (locatedActionOrdinal x) _
        (operationalOrdinalRelation (swappedOccurrenceFold result) x))
      (trans (cong (\site => fst (adjacentSwapOrdinalExhaustive (transitionCount earlier) site)) ordinal)
        (sym (o19AdjacentSourceOrdinalExact (transitionCount earlier) (locatedActionOrdinal y) _
          (operationalOrdinalRelation (swappedOccurrenceFold result) y))))

export
0 o19LocalOriginAtReachedOrdinal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, enter, exit, sourceLast, targetLast : SystemState name key value world error} ->
  {source : Transitions first sourceLast} -> {target : Transitions first targetLast} ->
  (chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {segment : Transitions enter exit} -> {absolute : Nat} ->
  (local : O19ForwardLocalHit name key world error value (finiteDerivationOccurrenceCorrespondence chain) segment absolute) ->
  {action : Action name key value world error} -> (occurrence : LocatedActionOccurrence action target) ->
  locatedActionOrdinal occurrence = forwardOrdinal (physicalHit local) ->
  OccursIn (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) occurrence)) segment
o19LocalOriginAtReachedOrdinal {source} chain local occurrence exact =
  o19SamePhysicalMember
    (replace {p = \n => O19PhysicalAt (locatedTransition (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) occurrence)) n source}
      (o19FiniteOriginCongruent chain occurrence (atLocation (forwardOccurrence (physicalHit local)))
        (trans exact (sym (atOrdinal (forwardOccurrence (physicalHit local))))))
      (o19LocatedPhysical (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) occurrence)))
    (o19LocatedPhysical (replayActionOrigin (finiteDerivationOccurrenceCorrespondence chain) (atLocation (forwardOccurrence (physicalHit local)))))
    (physicalOriginInSegment local)

||| At a real adjacent cut, CHECK whether its left edge is the relocation
||| of the selected original coordinate. On success use the actual K20
||| sealed replay, not an unchecked value occurrence or chosen new cursor.
export
0 o19SanctionedControlActivationAtCoordinate :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {sourceOrder, targetOrder : List name} -> (swap : AdjacentActorOrderSwap name sourceOrder targetOrder) ->
  {initial, finalState, first, middle, last : SystemState name key value world error} -> (source : Transitions initial finalState) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq sourceOrder source) ->
  (bundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safety : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks bundle) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  (current : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (earlier : Transitions initial first) -> (left : Transition first middle) -> (right : Transition middle last) ->
  (later : Transitions last (cursorFinal current)) ->
  (exact : appendTransitions earlier (MoreTransitions left (MoreTransitions right later)) = cursorTrace current) ->
  (coordinate : Nat) -> LT coordinate (transitionCount (blockBody (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)))) ->
  {controlled : name} -> (action : Action name key value world error) -> O19LocalControl controlled action ->
  (labelled : transitionAction left = action) -> PaperActivationStep right -> transitionActor right = actorRight swap ->
  Maybe (fiber : Fiber name key value world error **
    (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right **
      (AdjacentSwapResult name key world error value protocol nameEq keyEq (cursorTrace current) earlier left right later diamond,
       lookupFiber @{nameEq} controlled (registry first) = Just fiber,
       lookupFiber @{nameEq} controlled (registry (swappedMiddle diamond)) = Just fiber)))
o19SanctionedControlActivationAtCoordinate nameEq keyEq protocol swap source blocks bundle safety unique current earlier left right later exact coordinate bound action control labelled activation owned =
  case o19ForwardBodyPhysical (cursorDerivation current) (decomposedBlock blocks (actorLeft swap) (safetyLeftInOrder safety)) coordinate bound of
    chosen => case decEq (transitionCount earlier) (forwardOrdinal (physicalHit chosen)) of
      No other => Nothing
      Yes same => Just (o19SanctionedControlActivationAtOrigin nameEq keyEq protocol swap source blocks bundle safety unique current
        earlier left right later exact
        (o19LocalOriginAtReachedOrdinal (cursorDerivation current) chosen
          (locatedFirstAfterPrefix (cursorTrace current) earlier left (MoreTransitions right later) exact) same)
        action control labelled activation owned)
