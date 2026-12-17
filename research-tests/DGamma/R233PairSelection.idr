module DGamma.R233PairSelection

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19ReachedDecompositionSpike
import DGamma.R232ForcedTailExtension
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Select either of two physical windows by its actual member of the
||| two-actor roster. No state proof or name-only search is identified.
public export
0 r233SelectMemberWindow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left run) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right run) ->
  (selected : name) -> Elem selected [left,right] ->
  LocatedOpenEpisodeBlock name key world error value nameEq keyEq selected run
r233SelectMemberWindow leftBlock rightBlock _ Here = leftBlock
r233SelectMemberWindow leftBlock rightBlock _ (There Here) = rightBlock
r233SelectMemberWindow leftBlock rightBlock _ (There (There absent)) = void (uninhabited absent)

||| Distinct actors make each membership witness canonical in this roster.
export
0 r233PairMemberCanonical : {name : Type} -> {left, right : name} -> Not (left = right) ->
  (((chosen : Elem left [left,right]) -> chosen = Here),
   ((chosen : Elem right [left,right]) -> chosen = There Here))
r233PairMemberCanonical {name} {left} {right} distinct =
  (leftIsHere left right distinct, rightIsThere left right distinct)
  where
    0 leftIsHere : (a, b : name) -> Not (a = b) -> (chosen : Elem a [a,b]) -> chosen = Here
    leftIsHere a b different Here = Refl
    leftIsHere a _ different (There Here) = void (different Refl)
    leftIsHere a b different (There (There absent)) = void (uninhabited absent)

    0 rightIsThere : (a, b : name) -> Not (a = b) -> (chosen : Elem b [a,b]) -> chosen = There Here
    rightIsThere a _ different Here = void (different Refl)
    rightIsThere a b different (There Here) = Refl
    rightIsThere a b different (There (There absent)) = void (uninhabited absent)

||| A physical order proves the order of the actual selected windows for
||| every legitimate pair of memberships. No new native gap is fabricated.
export
0 r233OrderMembers :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (oldLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left run) ->
  (oldRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right run) ->
  Not (left = right) -> BlockBefore name key world error value nameEq keyEq run left right oldLeft oldRight ->
  (a, b : name) -> (am : Elem a [left,right]) -> (bm : Elem b [left,right]) -> BeforeIn a b [left,right] ->
  BlockBefore name key world error value nameEq keyEq run a b
    (r233SelectMemberWindow oldLeft oldRight a am) (r233SelectMemberWindow oldLeft oldRight b bm)
r233OrderMembers oldLeft oldRight distinct ordered a b am bm (BeforeHere Here) =
  rewrite Builtin.fst (r233PairMemberCanonical distinct) am in
  rewrite Builtin.snd (r233PairMemberCanonical distinct) bm in ordered
r233OrderMembers oldLeft oldRight distinct ordered a b am bm (BeforeHere (There absent)) = void (uninhabited absent)
r233OrderMembers oldLeft oldRight distinct ordered a b am bm (BeforeThere (BeforeHere absent)) = void (uninhabited absent)
r233OrderMembers oldLeft oldRight distinct ordered a b am bm (BeforeThere (BeforeThere absent)) = case absent of
  BeforeHere m impossible
  BeforeThere later impossible

||| A native pair and actual lifecycle coverage produce a complete two-
||| member decomposition. Disjointness is derived from the native order.
public export
0 r233TwoBlockDecomposition :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
  {first, last : SystemState name key value world error} ->
  (run : Transitions first last) ->
  (leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left run) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right run) ->
  Not (left = right) -> BlockBefore name key world error value nameEq keyEq run left right leftBlock rightBlock ->
  LifecycleActorsCovered [left,right] run -> ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run
r233TwoBlockDecomposition run leftBlock rightBlock distinct ordered covered =
  MkActorBlockDecomposition (r233SelectMemberWindow leftBlock rightBlock)
    (r233OrderMembers leftBlock rightBlock distinct ordered)
    (\a, b, am, bm, before => o19OrderedBlockRangesDisjoint run
      (r233SelectMemberWindow leftBlock rightBlock a am) (r233SelectMemberWindow leftBlock rightBlock b bm)
      (r233OrderMembers leftBlock rightBlock distinct ordered a b am bm before))
    covered

||| Extending the later window does not change its opening or the native
||| trace between the two openings. The old physical gap is the new gap.
export
0 r233RetainOrderWhenGrowingRight :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
  {first, last, newEnd : SystemState name key value world error} -> {run : Transitions first last} ->
  (oldLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left run) ->
  (oldRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right run) ->
  (oldOrder : BlockBefore name key world error value nameEq keyEq run left right oldLeft oldRight) ->
  (added : Transitions (blockEnd oldRight) newEnd) -> (rest : Transitions newEnd last) ->
  (exact : appendTransitions added rest = traceAfterBlock oldRight) ->
  (keepsOwner : InstalledTrace name key world error value nameEq keyEq right added) ->
  (grammar : ActorLifecycleOnly nameEq right (appendTransitions (blockBody oldRight) added)) ->
  (newOrder : BlockBefore name key world error value nameEq keyEq run left right oldLeft
    (rebuildLocatedWithControls oldRight added rest exact keepsOwner grammar) **
    betweenBlocks newOrder = betweenBlocks oldOrder)
r233RetainOrderWhenGrowingRight oldLeft oldRight oldOrder added rest exact keepsOwner grammar =
  (MkBlockBefore (betweenBlocks oldOrder) (blocksOrderedInGlobal oldOrder) ** Refl)

||| Reselect a rightmost window on the same original run and roster. The
||| promotion is part of the old physical suffix; its installedness and
||| append grammar are local inputs, not an already selected enlarged block.
||| Return its real native order, retained opening and exact width increase.
export
0 r233ReselectFinalWindow :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
  {first, last, newEnd : SystemState name key value world error} ->
  (run : Transitions first last) ->
  (old : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run) ->
  Not (left = right) ->
  (added : Transitions (blockEnd (decomposedBlock old right (There Here))) newEnd) ->
  (rest : Transitions newEnd last) ->
  (exact : appendTransitions added rest = traceAfterBlock (decomposedBlock old right (There Here))) ->
  (keepsOwner : InstalledTrace name key world error value nameEq keyEq right added) ->
  (grammar : ActorLifecycleOnly nameEq right (appendTransitions
    (blockBody (decomposedBlock old right (There Here))) added)) ->
  (chosen : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run **
    ordered : BlockBefore name key world error value nameEq keyEq run left right
      (decomposedBlock chosen left Here) (decomposedBlock chosen right (There Here)) **
    (transitionCount (betweenBlocks ordered) = transitionCount
      (betweenBlocks (decomposedBlocksFollowOrder old left right Here (There Here) (BeforeHere Here))),
     the (enter : SystemState name key value world error ** start : SystemState name key value world error **
          BeginStep nameEq keyEq right enter start)
       (blockPreStart (decomposedBlock chosen right (There Here)) **
        blockStart (decomposedBlock chosen right (There Here)) ** blockOpening (decomposedBlock chosen right (There Here))) =
       (blockPreStart (decomposedBlock old right (There Here)) **
        blockStart (decomposedBlock old right (There Here)) ** blockOpening (decomposedBlock old right (There Here))),
     actorBlockTransitionCount (decomposedBlock chosen right (There Here)) =
       actorBlockTransitionCount (decomposedBlock old right (There Here)) + transitionCount added))
r233ReselectFinalWindow {name} {key} {world} {error} {value} {nameEq} {keyEq} {left} {right}
  run old distinct added rest exact keepsOwner grammar =
    finish (r233RetainOrderWhenGrowingRight (decomposedBlock old left Here) (decomposedBlock old right (There Here))
      (decomposedBlocksFollowOrder old left right Here (There Here) (BeforeHere Here)) added rest exact keepsOwner grammar)
  where
    0 countAppend : {a, b, c : SystemState name key value world error} ->
      (before : Transitions a b) -> (after : Transitions b c) ->
      transitionCount (appendTransitions before after) = transitionCount before + transitionCount after
    countAppend NoTransitions after = Refl
    countAppend (MoreTransitions step tail) after = cong S (countAppend tail after)

    0 finish :
      (newOrder : BlockBefore name key world error value nameEq keyEq run left right
        (decomposedBlock old left Here) (rebuildLocatedWithControls (decomposedBlock old right (There Here))
          added rest exact keepsOwner grammar) **
        betweenBlocks newOrder = betweenBlocks (decomposedBlocksFollowOrder old left right Here (There Here) (BeforeHere Here))) ->
      (chosen : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run **
        ordered : BlockBefore name key world error value nameEq keyEq run left right
          (decomposedBlock chosen left Here) (decomposedBlock chosen right (There Here)) **
        (transitionCount (betweenBlocks ordered) = transitionCount
          (betweenBlocks (decomposedBlocksFollowOrder old left right Here (There Here) (BeforeHere Here))),
         the (enter : SystemState name key value world error ** start : SystemState name key value world error **
              BeginStep nameEq keyEq right enter start)
           (blockPreStart (decomposedBlock chosen right (There Here)) **
            blockStart (decomposedBlock chosen right (There Here)) ** blockOpening (decomposedBlock chosen right (There Here))) =
           (blockPreStart (decomposedBlock old right (There Here)) **
            blockStart (decomposedBlock old right (There Here)) ** blockOpening (decomposedBlock old right (There Here))),
         actorBlockTransitionCount (decomposedBlock chosen right (There Here)) =
           actorBlockTransitionCount (decomposedBlock old right (There Here)) + transitionCount added))
    finish (order ** gap) =
      (r233TwoBlockDecomposition run (decomposedBlock old left Here)
        (rebuildLocatedWithControls (decomposedBlock old right (There Here)) added rest exact keepsOwner grammar)
        distinct order (decomposedLifecycleCoverage old) ** order **
        (cong transitionCount gap, Refl, cong S (countAppend (blockBody (decomposedBlock old right (There Here))) added)))
