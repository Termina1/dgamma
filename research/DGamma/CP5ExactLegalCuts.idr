module DGamma.CP5ExactLegalCuts

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorTrace
import DGamma.CP5CanonicalCheckedWord
import DGamma.CP5CanonicalCursor
import DGamma.CP5GuardLegalIndependent
import DGamma.CP5L3R51OccursAfterAppend
import DGamma.CP5NativeCandidateIDs
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Action-alphabet inclusion, not a proof that a reordered guard succeeds.
||| In particular LAdvance acquires its rule tag at the new checked cut.
public export
0 NativeActionInclusion : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, end, originalEnd : SystemState name key value world error} ->
  Transitions initial end -> Transitions initial originalEnd -> Type
NativeActionInclusion {name} {key} {world} {error} {value} tape original =
  {action : Action name key value world error} -> LocatedActionOccurrence action tape -> LocatedActionOccurrence action original

export
0 selectedActionInclusion : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, endL, endR, originalEnd : SystemState name key value world error} ->
  {left : Transitions initial endL} -> {right : Transitions initial endR} -> {original : Transitions initial originalEnd} ->
  NativeCandidateIDs ne ke left right -> NativeActionInclusion left original -> NativeActionInclusion right original
selectedActionInclusion ids include at = include (DPair.fst (candidateIDPeerBack ids at))

||| A finite native route in the original literal action alphabet. The
||| retained fragment excludes recovery edges. Neither a source rule tag
||| nor an O-Insert reset evaluated somewhere else licenses the next move.
public export
data ExactLegalCut : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 initial, originalEnd : SystemState name key value world error} ->
  Transitions initial originalEnd -> SystemState name key value world error -> Type where
  ExactLegalOrigin : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne : DecEq name} -> {0 ke : DecEq key} -> {0 initial, originalEnd : SystemState name key value world error} ->
    {0 original : Transitions initial originalEnd} -> ExactLegalCut ne ke original initial
  ExactLegalStep : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne : DecEq name} -> {0 ke : DecEq key} -> {0 initial, originalEnd, before, after : SystemState name key value world error} ->
    {0 original : Transitions initial originalEnd} -> {0 action : Action name key value world error} -> {0 tag : RuleTag} ->
    ExactLegalCut ne ke original before -> LocatedActionOccurrence action original -> cursorSafeLabel action tag = True ->
    (0 checked : checkedApplyAction @{ne} @{ke} action before = Just (tag, after)) -> ExactLegalCut ne ke original after

export
0 legalLocatedOccurrence : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> {tape : Transitions initial final} ->
  {action : Action name key value world error} -> (at : LocatedActionOccurrence action tape) ->
  OccursIn (locatedTransition at) tape
legalLocatedOccurrence at = replace {p = OccursIn (locatedTransition at)} (actionOccurrenceDecomposition at)
  (l3r51OccursAfterAppend (beforeActionOccurrence at) (MoreTransitions (locatedTransition at) (afterActionOccurrence at)) OccursHere)

export
0 liftExactLegalCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, end, originalEnd, cut : SystemState name key value world error} ->
  {tape : Transitions initial end} -> {original : Transitions initial originalEnd} -> {actions : List (Action name key value world error)} ->
  (word : CanonicalWord ne ke actions tape) -> cursorWordSafe word = True -> bindings (registry initial) = [] ->
  NativeActionInclusion tape original -> GuardLegalCut ne ke tape cut -> ExactLegalCut ne ke original cut
liftExactLegalCut _ _ _ _ GuardOrigin = ExactLegalOrigin
liftExactLegalCut {ne} {ke} {tape} word safe empty include
    (GuardReached {action} {tag} reached (CheckedGuardMove {original = old} occurs checked)) =
  ExactLegalStep (liftExactLegalCut word safe empty include reached)
    (include (occursInGivesLocatedAction (Fired ne ke action tag old) tape occurs))
    (fst (cursorAtOccurrence word safe (literalCursorsEmpty ne _ empty) (Fired ne ke action tag old) occurs)) checked
