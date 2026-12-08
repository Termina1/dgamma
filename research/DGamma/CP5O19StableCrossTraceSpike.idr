module DGamma.CP5O19StableCrossTraceSpike

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5O19StableRootsSpike
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the witness's match/skip structure, not merely root birth membership.
||| The conclusion retains exact action identity and includes root controls.
export
0 sameNativeRootWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {leftFirst, leftLast, rightFirst, rightLast : SystemState name key value world error} ->
  {left : Transitions leftFirst leftLast} -> {right : Transitions rightFirst rightLast} ->
  {xs, ys : List (Action name key value world error)} ->
  SameExternalOrchestration nameEq left right ->
  StableRootTape nameEq left xs -> StableRootTape nameEq right ys -> xs = ys
sameNativeRootWord SameExternalOrchestrationEnd TapeEnd TapeEnd = Refl
sameNativeRootWord (SkipLeftInternal _ _ excluded rest) (TapeInternal _ _ _ tail) right =
  sameNativeRootWord rest tail right
sameNativeRootWord (SkipLeftInternal _ _ excluded rest) (TapeExternal _ _ root tail) right = void (excluded root)
sameNativeRootWord (SkipRightInternal _ _ excluded rest) left (TapeInternal _ _ _ tail) =
  sameNativeRootWord rest left tail
sameNativeRootWord (SkipRightInternal _ _ excluded rest) left (TapeExternal _ _ root tail) = void (excluded root)
sameNativeRootWord (MatchExternalInput _ _ _ root _ _ _ _ _ rest) (TapeInternal _ _ excluded _) right = void (excluded root)
sameNativeRootWord (MatchExternalInput _ _ _ _ _ _ root _ _ rest) left (TapeInternal _ _ excluded _) = void (excluded root)
sameNativeRootWord (MatchExternalInput _ _ _ _ _ _ _ leftExact rightExact rest)
  (TapeExternal _ _ _ leftTail) (TapeExternal _ _ _ rightTail) =
  cong2 (::) (trans leftExact (sym rightExact)) (sameNativeRootWord rest leftTail rightTail)

export
0 stableExternalSym : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {leftFirst, leftLast, rightFirst, rightLast : SystemState name key value world error} ->
  {left : Transitions leftFirst leftLast} -> {right : Transitions rightFirst rightLast} ->
  SameExternalOrchestration nameEq left right -> SameExternalOrchestration nameEq right left
stableExternalSym SameExternalOrchestrationEnd = SameExternalOrchestrationEnd
stableExternalSym (SkipLeftInternal step later excluded rest) = SkipRightInternal step later excluded (stableExternalSym rest)
stableExternalSym (SkipRightInternal step later excluded rest) = SkipLeftInternal step later excluded (stableExternalSym rest)
stableExternalSym (MatchExternalInput action left leftRest leftRoot right rightRest rightRoot leftEq rightEq rest) =
  MatchExternalInput action right rightRest rightRoot left leftRest leftRoot rightEq leftEq (stableExternalSym rest)

||| Actual Theorem-73 input correspondence and the two schedules' placement
||| projections give a relation on the two native canonical words.
export
0 stableCanonicalExternalRelation : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  {first, leftLast, rightLast : SystemState name key value world error} ->
  {left : Transitions first leftLast} -> {right : Transitions first rightLast} ->
  (same : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (lhs : CanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rhs : CanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  SameExternalOrchestration nameEq (canonicalTrace lhs) (canonicalTrace rhs)
stableCanonicalExternalRelation {nameEq} same lhs rhs =
  sameExternalOrchestrationTransitiveSpike nameEq
    (stableExternalSym (placementExternalInputsSame (inputPlacement lhs)))
    (sameExternalOrchestrationTransitiveSpike nameEq (sameExternalInputs same)
      (placementExternalInputsSame (inputPlacement rhs)))

export
0 stableCanonicalWordSame : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {protocol : RegistrationProtocol key value world error} ->
  (first : SystemState name key value world error) -> {leftLast, rightLast : SystemState name key value world error} ->
  {left : Transitions first leftLast} -> {right : Transitions first rightLast} ->
  (same : SameOrchestrationModuloGenerated nameEq keyEq left right) ->
  (lhs : CanonicalSchedule name key world error value protocol nameEq keyEq left) ->
  (rhs : CanonicalSchedule name key world error value protocol nameEq keyEq right) ->
  fst (nativeStableRootTape nameEq first (canonicalTrace lhs)) =
    fst (nativeStableRootTape nameEq first (canonicalTrace rhs))
stableCanonicalWordSame {nameEq} first same lhs rhs =
  sameNativeRootWord (stableCanonicalExternalRelation same lhs rhs)
    (snd (nativeStableRootTape nameEq first (canonicalTrace lhs)))
    (snd (nativeStableRootTape nameEq first (canonicalTrace rhs)))

||| Promote a real body head to a real global occurrence by using the owned
||| opening, frame and decomposition. Global ordinals are computed below from
||| this exact prefix, never guessed from root-name membership.
export
0 locateStableBlockRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {trace : Transitions first last} ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq actor trace) ->
  {action : Action name key value world error} ->
  (head : StableFirstRoot name key world error value nameEq (blockBody block) action) ->
  (occurrence : LocatedActionOccurrence action trace ** RootOrchestrationStep nameEq (locatedTransition occurrence))
locateStableBlockRoot block (MkStableFirstRoot (MkLocatedActionOccurrence source target earlier step later exact split) root excluded) =
  (MkLocatedActionOccurrence source target
    (appendTransitions (traceBeforeBlock block) (MoreTransitions (beginTransition (blockOpening block)) earlier))
    step (appendTransitions later (traceAfterBlock block)) exact
    (trans (appendTransitionsAssociative (traceBeforeBlock block)
      (MoreTransitions (beginTransition (blockOpening block)) earlier)
      (MoreTransitions step (appendTransitions later (traceAfterBlock block))))
      (trans (cong (\segment => appendTransitions (traceBeforeBlock block)
         (MoreTransitions (beginTransition (blockOpening block)) segment))
         (trans (sym (appendTransitionsAssociative earlier (MoreTransitions step later) (traceAfterBlock block)))
           (cong (\body => appendTransitions body (traceAfterBlock block)) split)))
        (blockDecomposition block))) ** root)

||| Return the physical position for a particular *occurrence* in the external
||| word. `Elem` distinguishes repeats; the label alone does not.
export
rootTapeOrdinal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {word : List (Action name key value world error)} ->
  {action : Action name key value world error} -> StableRootTape nameEq trace word -> Elem action word -> Nat
rootTapeOrdinal TapeEnd pos = absurd pos
rootTapeOrdinal (TapeInternal step rest excluded tail) pos = S (rootTapeOrdinal tail pos)
rootTapeOrdinal (TapeExternal step rest root tail) Here = Z
rootTapeOrdinal (TapeExternal step rest root tail) (There pos) = S (rootTapeOrdinal tail pos)

export
0 rootTapeOrdinalsIncrease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {word : List (Action name key value world error)} ->
  {left, right : Action name key value world error} -> (tape : StableRootTape nameEq trace word) ->
  (lower : Elem left word) -> (upper : Elem right word) ->
  LT (elemToNat lower) (elemToNat upper) -> LT (rootTapeOrdinal tape lower) (rootTapeOrdinal tape upper)
rootTapeOrdinalsIncrease TapeEnd position _ _ = absurd position
rootTapeOrdinalsIncrease (TapeInternal step rest excluded tail) lower upper earlier =
  LTESucc (rootTapeOrdinalsIncrease tail lower upper earlier)
rootTapeOrdinalsIncrease (TapeExternal step rest root tail) Here Here earlier = earlier
rootTapeOrdinalsIncrease (TapeExternal step rest root tail) Here (There upper) earlier = LTESucc LTEZero
rootTapeOrdinalsIncrease (TapeExternal step rest root tail) (There lower) Here earlier = void (case earlier of LTESucc contra impossible)
rootTapeOrdinalsIncrease (TapeExternal step rest root tail) (There lower) (There upper) (LTESucc earlier) =
  LTESucc (rootTapeOrdinalsIncrease tail lower upper earlier)

||| Map a root occurrence's *position* across the equal exact native words.
||| No arbitrary selection of another occurrence of the same repeated action.
export
0 transportRootRank : {a : Type} -> {action : a} -> {left, right : List a} ->
  left = right -> (pos : Elem action left) ->
  (matched : Elem action right ** elemToNat matched = elemToNat pos)
transportRootRank Refl pos = (pos ** Refl)

||| The matched rank is physically located and Root at the same indexed state.
export
0 rootTapeLocatedAtRank : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {first, last : SystemState name key value world error} ->
  {trace : Transitions first last} -> {word : List (Action name key value world error)} ->
  {action : Action name key value world error} -> (tape : StableRootTape nameEq trace word) -> (pos : Elem action word) ->
  (point : LocatedActionOccurrence action trace **
    (RootOrchestrationStep nameEq (locatedTransition point), locatedActionOrdinal point = rootTapeOrdinal tape pos))
rootTapeLocatedAtRank TapeEnd pos = absurd pos
rootTapeLocatedAtRank (TapeInternal head rest excluded tail) pos =
  case rootTapeLocatedAtRank tail pos of
    (MkLocatedActionOccurrence source target earlier step later exact split ** (root, ordinal)) =>
      (MkLocatedActionOccurrence source target (MoreTransitions head earlier) step later exact
        (cong (MoreTransitions head) split) ** (root, cong S ordinal))
rootTapeLocatedAtRank (TapeExternal {before} {middle} step rest root tail) Here =
  (MkLocatedActionOccurrence before middle NoTransitions step rest Refl Refl ** (root, Refl))
rootTapeLocatedAtRank (TapeExternal head rest external tail) (There pos) =
  case rootTapeLocatedAtRank tail pos of
    (MkLocatedActionOccurrence source target earlier step later exact split ** (root, ordinal)) =>
      (MkLocatedActionOccurrence source target (MoreTransitions head earlier) step later exact
        (cong (MoreTransitions head) split) ** (root, cong S ordinal))

||| Pairwise order transport for actual external events. The right locations
||| here need not be owned by the renamings of the left block owners.
export
0 nativeRootPairTransport : {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {leftFirst, leftLast, rightFirst, rightLast : SystemState name key value world error} ->
  {left : Transitions leftFirst leftLast} -> {right : Transitions rightFirst rightLast} ->
  {xs, ys : List (Action name key value world error)} ->
  {firstAction, secondAction : Action name key value world error} ->
  (same : SameExternalOrchestration nameEq left right) ->
  (leftTape : StableRootTape nameEq left xs) -> (rightTape : StableRootTape nameEq right ys) ->
  (earlier : Elem firstAction xs) -> (later : Elem secondAction xs) ->
  LT (elemToNat earlier) (elemToNat later) ->
  (earlierRight : Elem firstAction ys ** laterRight : Elem secondAction ys **
    (elemToNat earlierRight = elemToNat earlier, elemToNat laterRight = elemToNat later,
     LT (rootTapeOrdinal rightTape earlierRight) (rootTapeOrdinal rightTape laterRight)))
nativeRootPairTransport same leftTape rightTape earlier later ordered =
  case transportRootRank (sameNativeRootWord same leftTape rightTape) earlier of
    (earlierRight ** firstEq) => case transportRootRank (sameNativeRootWord same leftTape rightTape) later of
      (laterRight ** secondEq) => (earlierRight ** laterRight ** (firstEq, secondEq,
        rootTapeOrdinalsIncrease rightTape earlierRight laterRight
          (replace {p = \end => LT (elemToNat earlierRight) end} (sym secondEq)
            (replace {p = \start => LT start (elemToNat later)} (sym firstEq) ordered))))
