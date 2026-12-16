module DGamma.CP5ConfluenceSortCuts

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import DGamma.CP5ConfluenceSortPlacement
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total

||| Equality of checked traces identifies the intermediate state as well as
||| the head and tail, without any equality test on states.
0 equalSortHeads :
  {first, leftMiddle, rightMiddle, last : SystemState name key value world error} ->
  {left : Transition first leftMiddle} -> {leftTail : Transitions leftMiddle last} ->
  {right : Transition first rightMiddle} -> {rightTail : Transitions rightMiddle last} ->
  MoreTransitions left leftTail = MoreTransitions right rightTail ->
  (middleEqual : leftMiddle = rightMiddle **
    (replace {p = Transition first} middleEqual left = right,
     replace {p = \s => Transitions s last} middleEqual leftTail = rightTail))
equalSortHeads Refl = (Refl ** (Refl, Refl))

||| The earlier of two cuts on the same checked trace factors the later prefix.
||| No equality decision on world states or function-valued fibers is needed.
export
0 sortPrefixFactor :
  {first, earlyCut, lateCut, last : SystemState name key value world error} ->
  (early : Transitions first earlyCut) -> (late : Transitions first lateCut) ->
  (earlyTail : Transitions earlyCut last) -> (lateTail : Transitions lateCut last) ->
  LTE (transitionCount early) (transitionCount late) ->
  appendTransitions early earlyTail = appendTransitions late lateTail ->
  (gap : Transitions earlyCut lateCut ** appendTransitions early gap = late)
sortPrefixFactor NoTransitions late earlyTail lateTail bound same = (late ** Refl)
sortPrefixFactor (MoreTransitions _ _) NoTransitions _ _ bound _ = absurd bound
sortPrefixFactor (MoreTransitions left ls) (MoreTransitions right rs)
  earlyTail lateTail (LTESucc bound) same =
    case equalSortHeads same of
      (Refl ** (headsEqual, tailsEqual)) =>
        case sortPrefixFactor ls rs earlyTail lateTail bound tailsEqual of
          (gap ** exact) => (gap ** trans (cong (MoreTransitions left) exact)
            (cong (\step => MoreTransitions step rs) headsEqual))

0 sortAppendCount :
  {first, middle, last : SystemState name key value world error} ->
  (left : Transitions first middle) -> (right : Transitions middle last) ->
  transitionCount (appendTransitions left right) = transitionCount left + transitionCount right
sortAppendCount NoTransitions right = Refl
sortAppendCount (MoreTransitions _ rest) right = cong S (sortAppendCount rest right)

||| Numeric half-open separation of blocks on the same trace gives the
||| actual checked gap required by CP3, not just an inequality between labels.
export
0 sortSeparatedBlocks :
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {earlier, later : name} ->
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} ->
  (left : LocatedOpenEpisodeBlock name key world error value nameEq keyEq earlier trace) ->
  (right : LocatedOpenEpisodeBlock name key world error value nameEq keyEq later trace) ->
  LTE (transitionCount (traceBeforeBlock left) + S (transitionCount (blockBody left)))
    (transitionCount (traceBeforeBlock right)) ->
  BlockBefore name key world error value nameEq keyEq trace earlier later left right
sortSeparatedBlocks {trace} left right separated =
  case sortPrefixFactor
    (appendTransitions (traceBeforeBlock left) (MoreTransitions (beginTransition (blockOpening left)) (blockBody left)))
    (traceBeforeBlock right) (traceAfterBlock left)
    (MoreTransitions (beginTransition (blockOpening right)) (appendTransitions (blockBody right) (traceAfterBlock right)))
    (replace {p = \n => LTE n (transitionCount (traceBeforeBlock right))}
      (sym (sortAppendCount (traceBeforeBlock left) (MoreTransitions (beginTransition (blockOpening left)) (blockBody left)))) separated)
    (trans (appendTransitionsAssociative (traceBeforeBlock left)
       (MoreTransitions (beginTransition (blockOpening left)) (blockBody left)) (traceAfterBlock left))
      (trans (blockDecomposition left) (sym (blockDecomposition right)))) of
    (gap ** aligned) => MkBlockBefore gap
      (trans (cong (\prior => appendTransitions prior (MoreTransitions (beginTransition (blockOpening right)) NoTransitions))
        (sym aligned))
        (appendTransitionsAssociative
          (appendTransitions (traceBeforeBlock left) (MoreTransitions (beginTransition (blockOpening left)) (blockBody left)))
          gap (MoreTransitions (beginTransition (blockOpening right)) NoTransitions)))

||| Read every native action, retaining its full parameters.
public export
0 sortActionWord : Transitions {name} {key} {value} {world} {error} first last ->
  List (Action name key value world error)
sortActionWord = traceActionFold name key world error value _ (::) []

||| Trace concatenation is ordinary concatenation after observing actions.
export
0 sortActionWordAppend :
  {first, middle, last : SystemState name key value world error} ->
  (prior : Transitions first middle) -> (later : Transitions middle last) ->
  sortActionWord (appendTransitions prior later) = sortActionWord prior ++ sortActionWord later
sortActionWordAppend NoTransitions later = Refl
sortActionWordAppend (MoreTransitions step rest) later =
  cong (transitionAction step ::) (sortActionWordAppend rest later)

||| Every observed label reifies to an actual checked occurrence on that trace.
export
0 sortLocateAction :
  {first, last : SystemState name key value world error} ->
  (trace : Transitions first last) -> {action : Action name key value world error} ->
  Elem action (sortActionWord trace) -> LocatedActionOccurrence action trace
sortLocateAction NoTransitions member = absurd member
sortLocateAction (MoreTransitions step rest) Here =
  MkLocatedActionOccurrence _ _ NoTransitions step rest Refl Refl
sortLocateAction (MoreTransitions step rest) (There later) =
  case sortLocateAction rest later of
    MkLocatedActionOccurrence before after prior located suffix exact decomposed =>
      MkLocatedActionOccurrence before after (MoreTransitions step prior) located suffix exact
        (cong (MoreTransitions step) decomposed)

||| The converse starts from the occurrence's own dependent decomposition.
export
0 sortActionMember :
  {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {action : Action name key value world error} ->
  LocatedActionOccurrence action trace -> Elem action (sortActionWord trace)
sortActionMember {trace} {action} (MkLocatedActionOccurrence _ _ prior step later exact decomposed) =
  replace {p = \word => Elem action word}
    (trans (sym (sortActionWordAppend prior (MoreTransitions step later))) (cong sortActionWord decomposed))
    (inRight (sortActionWord prior) (sortActionWord later) exact)
  where
    0 inRight : (left, right : List a) -> {expected, seen : a} ->
      seen = expected -> Elem expected (left ++ (seen :: right))
    inRight [] right Refl = Here
    inRight (_ :: rest) right same = There (inRight rest right same)

||| One sealed swap changes the literal action word by its one exact
||| transposition; replay does not add, erase, or rename an action.
export
0 sortSwappedWord :
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {first, before, middle, after, last : SystemState name key value world error} ->
  {trace : Transitions first last} ->
  (prior : Transitions first before) ->
  (left : Transition before middle) -> (right : Transition middle after) ->
  (suffix : Transitions after last) ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  (result : AdjacentSwapResult name key world error value protocol nameEq keyEq trace prior left right suffix diamond) ->
  sortActionWord (swappedTrace result) = sortActionWord prior ++
    (transitionAction right :: transitionAction left :: sortActionWord suffix)
sortSwappedWord {name} {key} {world} {error} {value} {nameEq} {keyEq}
  prior left right suffix diamond result =
  trans (cong sortActionWord (swappedDecomposition result))
    (trans (sortActionWordAppend prior
        (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) (replayedSuffix result))))
      (cong (sortActionWord prior ++) (cong2 (::) (movedRightAction diamond)
        (cong2 (::) (movedLeftAction diamond)
         (sealedSuffixActionFoldSame name key world error value nameEq keyEq _ (::) [] (sealedSuffixReplay result))))))

||| Traverse the exact replay derivation to retain any given action label.
||| Raw-name uniqueness is not needed for membership, only for identifying the
||| correct birth ordinal after this forward reification.
export
0 sortReplayRetainsAction :
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {first, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions first sourceFinal} -> {target : Transitions first targetFinal} ->
  (derivation : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  {action : Action name key value world error} ->
  Elem action (sortActionWord source) -> Elem action (sortActionWord target)
sortReplayRetainsAction FiniteAdjacentSwapDone member = member
sortReplayRetainsAction {action}
  (FiniteAdjacentSwapStep source prior left right suffix _ diamond result target rest) member =
  sortReplayRetainsAction rest
    (replace {p = Elem action} (sym (sortSwappedWord prior left right suffix diamond result))
     (swapMember (sortActionWord prior) (sortActionWord suffix)
      (replace {p = Elem action}
        (trans (cong sortActionWord (sym (originalDecomposition result)))
          (sortActionWordAppend prior (MoreTransitions left (MoreTransitions right suffix)))) member)))
  where
    0 swapMember : {item, x, y : a} -> (prior, later : List a) ->
      Elem item (prior ++ (x :: y :: later)) -> Elem item (prior ++ (y :: x :: later))
    swapMember [] later Here = There Here
    swapMember [] later (There Here) = Here
    swapMember [] later (There (There trailing)) = There (There trailing)
    swapMember (_ :: rest) later Here = Here
    swapMember (_ :: rest) later (There present) = There (swapMember rest later present)

||| Realize a retained child insertion as the same sort of birth CP3 uses.
0 sortGeneratedAt :
  LocatedActionOccurrence (OInsert child (ChildOf parent) component) trace ->
  LocatedGeneratedRegistration child parent component trace
sortGeneratedAt (MkLocatedActionOccurrence before after prior step later exact decomposed) =
  MkLocatedGeneratedRegistration before after prior step later exact decomposed

||| On a unique-birth trace, matching the concrete child insertion action is
||| enough to identify its generation. No equality on components is assumed.
0 sortSameBirth :
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  UniqueRawNameInsertions name key world error value nameEq keyEq trace ->
  {child, parent : name} -> {component : Component key value world error} ->
  (left, right : LocatedGeneratedRegistration child parent component trace) ->
  registrationGeneration left = registrationGeneration right
sortSameBirth unique {child} {parent} {component} left right =
  cong (MkRegistrationGeneration child)
    (uniqueInsertionPosition unique child (ChildOf parent) (ChildOf parent) component component
      (generatedRegistrationActionOccurrence left) (generatedRegistrationActionOccurrence right))

||| No child births are withdrawn by sorting. Forward coverage is obtained
||| from the literal replay; the backwards map is the sealed occurrence fold.
export
0 sortRegistrationTree :
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {first, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions first sourceFinal} -> {target : Transitions first targetFinal} ->
  (derivation : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq target ->
  CanonicalRegistrationCorrespondence source target []
sortRegistrationTree {source} {target} derivation sourceUnique targetUnique =
  MkCanonicalRegistrationCorrespondence origin
    (\occurrence => Right (forward occurrence ** sortSameBirth sourceUnique (origin (forward occurrence)) occurrence))
    (\left, right, _ => sortSameBirth targetUnique left right)
    (\generation, withdrawn => absurd withdrawn)
  where
    0 origin : {child, parent : name} -> {component : Component key value world error} ->
      LocatedGeneratedRegistration child parent component target ->
      LocatedGeneratedRegistration child parent component source
    origin = replayGeneratedRegistrationOrigin (finiteDerivationOccurrenceCorrespondence derivation)

    0 forward : {child, parent : name} -> {component : Component key value world error} ->
      LocatedGeneratedRegistration child parent component source ->
      LocatedGeneratedRegistration child parent component target
    forward occurrence = sortGeneratedAt (sortLocateAction target
      (sortReplayRetainsAction derivation (sortActionMember (generatedRegistrationActionOccurrence occurrence))))

||| Fold the guarantees of a local replay route at its exact checked target.
||| A route can make intermediate moves that need not individually reduce the
||| sorting rank, but none of them may change the external input word.
public export
record SortReplayTransport
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error)
  (nameEq : DecEq name) (keyEq : DecEq key)
  {first, sourceFinal, targetFinal : SystemState name key value world error}
  (source : Transitions first sourceFinal) (target : Transitions first targetFinal) where
  constructor MkSortReplayTransport
  0 sortReplayedPremises : ReplayInvariantBundle name key world error value protocol nameEq keyEq target
  0 sortReplayedExternal : SameExternalOrchestration nameEq source target
  0 sortReplayedEndpoint : RelationalReplayEndpoint name key world error value nameEq keyEq sourceFinal targetFinal

export
0 sortReplayTransport :
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {first, sourceFinal, targetFinal : SystemState name key value world error} ->
  {source : Transitions first sourceFinal} -> {target : Transitions first targetFinal} ->
  FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  SortReplayTransport name key world error value protocol nameEq keyEq source target
sortReplayTransport {nameEq} {keyEq} {sourceFinal} {source} FiniteAdjacentSwapDone premises =
  MkSortReplayTransport premises (sameExternalOrchestrationReflexiveSpike nameEq source)
    (relationalReplayEndpointReflexiveSpike nameEq keyEq sourceFinal (replayFinalWellFormed premises))
sortReplayTransport {nameEq} {keyEq} {sourceFinal} {targetFinal}
  (FiniteAdjacentSwapStep source prior left right suffix orientation diamond result target tail) premises =
    case sortReplayTransport tail (swappedPremises result) of
      MkSortReplayTransport reached external endpoint =>
        MkSortReplayTransport reached
          (sameExternalOrchestrationTransitiveSpike nameEq (swappedSameExternalInputs result) external)
          (relationalReplayEndpointTransitiveSpike nameEq keyEq sourceFinal (replayedFinal result) targetFinal
            (swappedEndpoint result) endpoint)

||| Terminal geometry for the requested order. Scalar separation is checked
||| against the actual blocks on a single trace; the sorter recovers their
||| checked gaps. The placement condition is availability-aware (CP3 A8).
public export
record CanonicalSortReady
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (order : List name)
  {first, originalFinal, currentFinal : SystemState name key value world error}
  (original : Transitions first originalFinal)
  (trace : Transitions first currentFinal) where
  constructor MkCanonicalSortReady
  readyBlock : (actor : name) -> Elem actor order ->
    LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace
  0 readySeparated : (earlier, later : name) ->
    (earlyMember : Elem earlier order) -> (lateMember : Elem later order) ->
    BeforeIn earlier later order ->
    LTE (transitionCount (traceBeforeBlock (readyBlock earlier earlyMember)) +
      S (transitionCount (blockBody (readyBlock earlier earlyMember))))
      (transitionCount (traceBeforeBlock (readyBlock later lateMember)))
  0 readyEarliestRoots : SortEarliestRoots nameEq keyEq trace

||| Local progress for one reached trace. A nonempty checked route preserves
||| exact replay provenance; its overall rank decreases, permitting detours
||| inside a route when moving an orchestration input requires several swaps.
public export
data CanonicalSortProgress :
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {protocol : RegistrationProtocol key value world error} ->
  {order : List name} ->
  {first, originalFinal, currentFinal : SystemState name key value world error} ->
  (original : Transitions first originalFinal) ->
  (current : Transitions first currentFinal) ->
  ({last : SystemState name key value world error} -> Transitions first last -> Nat) -> Type where
  SortReady :
    {0 first, originalFinal, currentFinal : SystemState name key value world error} ->
    {0 original : Transitions first originalFinal} -> {0 current : Transitions first currentFinal} ->
    {0 order : List name} ->
    {0 rank : {last : SystemState name key value world error} -> Transitions first last -> Nat} ->
    CanonicalSortReady name key world error value nameEq keyEq order original current ->
    CanonicalSortProgress {nameEq} {keyEq} {protocol} {order} original current rank
  SortAdvance :
    {0 first, originalFinal, currentFinal, nextFinal : SystemState name key value world error} ->
    {0 original : Transitions first originalFinal} -> {0 current : Transitions first currentFinal} ->
    {0 order : List name} ->
    {0 rank : {last : SystemState name key value world error} -> Transitions first last -> Nat} ->
    (next : Transitions first nextFinal) ->
    NonEmptyFiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq current next ->
    (0 decreases : LT (rank next) (rank current)) ->
    CanonicalSortProgress {nameEq} {keyEq} {protocol} {order} original current rank
