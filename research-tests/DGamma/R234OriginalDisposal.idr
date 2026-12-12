module DGamma.R234OriginalDisposal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R232ForcedTailExtension
import DGamma.R233PairSelection
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Erased-use view of the first two source transitions. Only name equality,
||| root parent shape and stored history are inspected by recognition.
public export
record OriginalDisposal
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (owner : name) (history : List name)
  {before, final : SystemState name key value world error}
  (suffix : Transitions before final) where
  constructor MkOriginalDisposal
  disposalRoot : name
  disposalResident : Fiber name key value world error
  disposalMiddle : SystemState name key value world error
  disposalEnd : SystemState name key value world error
  disposalRest : Transitions disposalEnd final
  0 disposalForeign : Not (owner = disposalRoot)
  0 disposalBundled : Elem disposalRoot history
  0 disposalFound : lookupFiber @{nameEq} disposalRoot (registry before) = Just disposalResident
  0 disposalRooted : fiberParent disposalResident = Root
  0 disposalRetire : checkedApplyAction @{nameEq} @{keyEq} (ORetire disposalRoot) before = Just (ORetireTag, disposalMiddle)
  0 disposalRemove : checkedApplyAction @{nameEq} @{keyEq} (ORemove disposalRoot) disposalMiddle = Just (ORemoveTag, disposalEnd)
  0 disposalSplit : MoreTransitions (Fired nameEq keyEq (ORetire disposalRoot) ORetireTag disposalRetire)
    (MoreTransitions (Fired nameEq keyEq (ORemove disposalRoot) ORemoveTag disposalRemove) disposalRest) = suffix

||| An erased decision over an aligned trace, not a second evaluator run.
||| A wrong action, tag, actor, owner, history member, or parent is not accepted.
public export
0 r234RecognizeDisposal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (owner : name) -> (history : List name) ->
  {before, final : SystemState name key value world error} ->
  (suffix : Transitions before final) -> AlignedTransitions name key world error value nameEq keyEq suffix ->
  Maybe (OriginalDisposal name key world error value nameEq keyEq owner history suffix)
r234RecognizeDisposal {name} {key} {world} {error} {value} nameEq keyEq owner history {before} {final} _
  (AlignedStep {middle} (ORetire retiring) ORetireTag retire _
    (AlignedStep {middle = finish} (ORemove removing) ORemoveTag remove rest _)) =
  sameRoot retiring removing retire remove rest (decEq @{nameEq} retiring removing)
  where
    0 sameRoot : (a, b : name) ->
      (retired : checkedApplyAction @{nameEq} @{keyEq} (ORetire a) before = Just (ORetireTag, middle)) ->
      (removed : checkedApplyAction @{nameEq} @{keyEq} (ORemove b) middle = Just (ORemoveTag, finish)) ->
      (tail : Transitions finish final) ->
      Dec (a = b) -> Maybe (OriginalDisposal name key world error value nameEq keyEq owner history
        (MoreTransitions (Fired {before = before} {afterState = middle} nameEq keyEq (ORetire a) ORetireTag retired)
          (MoreTransitions (Fired {before = middle} {afterState = finish} nameEq keyEq (ORemove b) ORemoveTag removed) tail)))
    sameRoot a b retired removed tail (No different) = Nothing
    sameRoot a _ retired removed tail (Yes Refl) = observe (decEq @{nameEq} owner a) (isElem @{nameEq} a history)
      (lookupFiber @{nameEq} a (registry before)) Refl
      where
        0 observe : Dec (owner = a) -> Dec (Elem a history) ->
          (cell : Maybe (Fiber name key value world error)) -> lookupFiber @{nameEq} a (registry before) = cell ->
          Maybe (OriginalDisposal name key world error value nameEq keyEq owner history
            (MoreTransitions (Fired {before = before} {afterState = middle} nameEq keyEq (ORetire a) ORetireTag retired)
              (MoreTransitions (Fired {before = middle} {afterState = finish} nameEq keyEq (ORemove a) ORemoveTag removed) tail)))
        observe (No foreign) (Yes bundled) (Just fiber) found = readParent (fiberParent fiber) Refl
          where
            0 readParent : (parent : Parent name) -> fiberParent fiber = parent ->
              Maybe (OriginalDisposal name key world error value nameEq keyEq owner history
                (MoreTransitions (Fired {before = before} {afterState = middle} nameEq keyEq (ORetire a) ORetireTag retired)
                  (MoreTransitions (Fired {before = middle} {afterState = finish} nameEq keyEq (ORemove a) ORemoveTag removed) tail)))
            readParent Root rooted = Just (MkOriginalDisposal a fiber middle finish tail foreign bundled found rooted retired removed Refl)
            readParent (ChildOf _) rooted = Nothing
        observe _ _ _ _ = Nothing
r234RecognizeDisposal nameEq keyEq owner history suffix aligned = Nothing

||| The selected window's own global split gives alignment of its suffix.
||| This does not read a separately asserted pair of edges.
public export
0 r234OriginalSuffixAlignment :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (old : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner run) ->
  AlignedTransitions name key world error value nameEq keyEq run ->
  AlignedTransitions name key world error value nameEq keyEq (traceAfterBlock old)
r234OriginalSuffixAlignment {name} {key} {world} {error} {value} {nameEq} {keyEq} old aligned =
  Builtin.snd (alignedAppendSplit (actorBlockTrace old) (traceAfterBlock old)
    (Builtin.snd (alignedAppendSplit (traceBeforeBlock old)
      (appendTransitions (actorBlockTrace old) (traceAfterBlock old))
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym (blockDecomposition old)) aligned))))

||| The promoted prefix consists of the two checked, ordered native edges.
public export
0 r234DisposalPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} -> {history : List name} ->
  {before, final : SystemState name key value world error} -> {suffix : Transitions before final} ->
  (found : OriginalDisposal name key world error value nameEq keyEq owner history suffix) ->
  Transitions before (disposalEnd found)
r234DisposalPrefix {nameEq} {keyEq} found = MoreTransitions
  (Fired nameEq keyEq (ORetire (disposalRoot found)) ORetireTag (disposalRetire found))
  (MoreTransitions (Fired nameEq keyEq (ORemove (disposalRoot found)) ORemoveTag (disposalRemove found)) NoTransitions)

||| A recognized prefix advances by exactly two native transitions. The
||| foreign owner stays installed, and only the Remove clears the binding.
export
0 r234DisposalConsequences :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} -> {history : List name} ->
  {before, final : SystemState name key value world error} -> {suffix : Transitions before final} ->
  (found : OriginalDisposal name key world error value nameEq keyEq owner history suffix) ->
  installedAt @{nameEq} owner before = True ->
  (InstalledTrace name key world error value nameEq keyEq owner (r234DisposalPrefix found),
   lookupFiber @{nameEq} (disposalRoot found) (registry (disposalMiddle found)) = Just (retireFiber (disposalResident found)),
   lookupFiber {name} {key} {value} {world} {error} @{nameEq}
     (disposalRoot found) (registry (disposalEnd found)) = Nothing,
   transitionCount suffix = S (S (transitionCount (disposalRest found))))
r234DisposalConsequences {name} {key} {world} {error} {value} {nameEq} {keyEq} {owner} {before} {suffix}
  found installed = make (retireKeepsOwnerAndRoot nameEq keyEq owner (disposalRoot found) (disposalForeign found)
    before (disposalMiddle found) (disposalResident found) (disposalFound found) installed ORetireTag (disposalRetire found))
  where
    0 make : (installedAt @{nameEq} owner (disposalMiddle found) = True,
      lookupFiber @{nameEq} (disposalRoot found) (registry (disposalMiddle found)) = Just (retireFiber (disposalResident found))) ->
      (InstalledTrace name key world error value nameEq keyEq owner (r234DisposalPrefix found),
       lookupFiber @{nameEq} (disposalRoot found) (registry (disposalMiddle found)) = Just (retireFiber (disposalResident found)),
       lookupFiber {name} {key} {value} {world} {error} @{nameEq}
         (disposalRoot found) (registry (disposalEnd found)) = Nothing,
       transitionCount suffix = S (S (transitionCount (disposalRest found))))
    make (atMiddle, present) = finish (removeKeepsOwner nameEq keyEq owner (disposalRoot found) (disposalForeign found)
      (disposalMiddle found) (disposalEnd found) atMiddle ORemoveTag (disposalRemove found))
      where
        0 finish : (installedAt @{nameEq} owner (disposalEnd found) = True,
          lookupFiber {name} {key} {value} {world} {error} @{nameEq}
            (disposalRoot found) (registry (disposalEnd found)) = Nothing) ->
          (InstalledTrace name key world error value nameEq keyEq owner (r234DisposalPrefix found),
           lookupFiber @{nameEq} (disposalRoot found) (registry (disposalMiddle found)) = Just (retireFiber (disposalResident found)),
           lookupFiber {name} {key} {value} {world} {error} @{nameEq}
             (disposalRoot found) (registry (disposalEnd found)) = Nothing,
           transitionCount suffix = S (S (transitionCount (disposalRest found))))
        finish (atEnd, absent) =
          (InstalledStep (ORetire (disposalRoot found)) ORetireTag (disposalRetire found) _ installed
            (InstalledStep (ORemove (disposalRoot found)) ORemoveTag (disposalRemove found) NoTransitions atMiddle
              (InstalledEnd atEnd)),
           present, absent, sym (cong transitionCount (disposalSplit found)))

||| The already-selected body's constructive grammar, before any extension.
||| Its local history starts empty at this very core.
public export
record OriginalForcedBody
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (owner : name)
  {first, cut : SystemState name key value world error}
  (body : Transitions first cut) where
  constructor MkOriginalForcedBody
  coreEnd : SystemState name key value world error
  originalCore : Transitions first coreEnd
  originalTail : Transitions coreEnd cut
  0 originalCoreGrammar : ActorLifecycleCore nameEq owner originalCore
  0 originalTailGrammar : OrderedForcedRootBundle nameEq owner originalCore [] originalTail
  0 originalBodySplit : body = appendTransitions originalCore originalTail

||| Recover the old core, tail and release-bearing tape without inspecting
||| component equality or inventing a root history for an empty wrapper.
public export
0 r234ViewOriginalForcedBody :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {owner : name} ->
  {first, cut : SystemState name key value world error} -> {body : Transitions first cut} ->
  ActorLifecycleOnly nameEq owner body -> Maybe (OriginalForcedBody name key world error value nameEq owner body)
r234ViewOriginalForcedBody (ActorWithoutForcedRoots _ _) = Nothing
r234ViewOriginalForcedBody (ActorWithForcedRoots core grammar tail tape) =
  Just (MkOriginalForcedBody _ core tail grammar tape Refl)

||| Append the pair to the actual tape, preserving the previous release
||| reasons and using the observed historical member at both controls.
export
0 r234AppendRecognizedDisposal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner : name} ->
  {first, before, final : SystemState name key value world error} ->
  {body : Transitions first before} -> {suffix : Transitions before final} ->
  (old : OriginalForcedBody name key world error value nameEq owner body) ->
  (found : OriginalDisposal name key world error value nameEq keyEq owner
    (forcedHistoryAtEnd [] (originalTailGrammar old)) suffix) ->
  lookupFiber @{nameEq} (disposalRoot found) (registry (disposalMiddle found)) = Just (retireFiber (disposalResident found)) ->
  ActorLifecycleOnly nameEq owner (appendTransitions body (r234DisposalPrefix found))
r234AppendRecognizedDisposal {nameEq} {keyEq} {owner} {body} old found present =
  replace {p = ActorLifecycleOnly nameEq owner}
    (trans (sym (appendTransitionsAssociative (originalCore old) (originalTail old) (r234DisposalPrefix found)))
      (cong (\earlier => appendTransitions earlier (r234DisposalPrefix found)) (sym (originalBodySplit old))))
    (ActorWithForcedRoots (originalCore old) (originalCoreGrammar old)
      (appendTransitions (originalTail old) (r234DisposalPrefix found))
      (appendForcedControls (r234DisposalPrefix found) [] (originalTailGrammar old)
        (ForcedBundleRetire (disposalRoot found) (disposalResident found)
          (Fired nameEq keyEq (ORetire (disposalRoot found)) ORetireTag (disposalRetire found))
          (MoreTransitions (Fired nameEq keyEq (ORemove (disposalRoot found)) ORemoveTag (disposalRemove found)) NoTransitions)
          (disposalBundled found) (disposalFound found) (disposalRooted found) Refl
          (ForcedBundleRemove (disposalRoot found) (retireFiber (disposalResident found))
            (Fired nameEq keyEq (ORemove (disposalRoot found)) ORemoveTag (disposalRemove found)) NoTransitions
            (disposalBundled found) present (trans (fiberParentRetireHint (disposalResident found)) (disposalRooted found))
            Refl ForcedBundleEnd))))

||| On recognition success, the new end follows both checked controls.
||| The retained left, exact body append and remainder are construction invariants, not record fields.
public export
record OriginalPairReselection
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key) (left, right : name)
  {first, final : SystemState name key value world error}
  (run : Transitions first final)
  (old : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run) where
  constructor MkOriginalPairReselection
  originalForced : OriginalForcedBody name key world error value nameEq right (blockBody (decomposedBlock old right (There Here)))
  controls : OriginalDisposal name key world error value nameEq keyEq right
    (forcedHistoryAtEnd [] (originalTailGrammar originalForced)) (traceAfterBlock (decomposedBlock old right (There Here)))
  reselected : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run
  reselectedOrder : BlockBefore name key world error value nameEq keyEq run left right
    (decomposedBlock reselected left Here) (decomposedBlock reselected right (There Here))
  0 unchangedGap : transitionCount (betweenBlocks reselectedOrder) = transitionCount
    (betweenBlocks (decomposedBlocksFollowOrder old left right Here (There Here) (BeforeHere Here)))
  0 unchangedOpening : the (pre : SystemState name key value world error ** start : SystemState name key value world error **
    BeginStep nameEq keyEq right pre start)
    (blockPreStart (decomposedBlock reselected right (There Here)) ** blockStart (decomposedBlock reselected right (There Here)) **
      blockOpening (decomposedBlock reselected right (There Here))) =
    (blockPreStart (decomposedBlock old right (There Here)) ** blockStart (decomposedBlock old right (There Here)) **
      blockOpening (decomposedBlock old right (There Here)))
  0 advancedEnd : blockEnd (decomposedBlock reselected right (There Here)) = disposalEnd controls
  0 advancedWidth : actorBlockTransitionCount (decomposedBlock reselected right (There Here)) =
    actorBlockTransitionCount (decomposedBlock old right (There Here)) + 2
  0 residentAfterRetire : lookupFiber @{nameEq} (disposalRoot controls) (registry (disposalMiddle controls)) =
    Just (retireFiber (disposalResident controls))
  0 absentAfterRemove : lookupFiber {name} {key} {value} {world} {error} @{nameEq}
    (disposalRoot controls) (registry (disposalEnd controls)) = Nothing
  0 advancedSuffix : transitionCount (traceAfterBlock (decomposedBlock old right (There Here))) =
    S (S (transitionCount (traceAfterBlock (decomposedBlock reselected right (There Here)))))

||| Only the original decomposition, alignment and distinct roster are
||| supplied. The actual old grammar and exact suffix determine promotion.
public export
0 r234ReselectOriginalPair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (left, right : name) -> Not (left = right) ->
  {first, final : SystemState name key value world error} ->
  (run : Transitions first final) ->
  (old : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run) ->
  AlignedTransitions name key world error value nameEq keyEq run ->
  Maybe (OriginalPairReselection name key world error value nameEq keyEq left right run old)
r234ReselectOriginalPair {name} {key} {world} {error} {value}
  nameEq keyEq left right distinct {first} {final} run old aligned =
  find (r234ViewOriginalForcedBody (blockActorOnly (decomposedBlock old right (There Here))))
  where
    0 oldLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left run
    oldLeft = decomposedBlock old left Here

    0 oldRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right run
    oldRight = decomposedBlock old right (There Here)

    0 suffixAligned : AlignedTransitions name key world error value nameEq keyEq (traceAfterBlock oldRight)
    suffixAligned = r234OriginalSuffixAlignment oldRight aligned

    0 before : BlockBefore name key world error value nameEq keyEq run left right oldLeft oldRight
    before = decomposedBlocksFollowOrder old left right Here (There Here) (BeforeHere Here)

    0 countAppend : {a, b, c : SystemState name key value world error} ->
      (xs : Transitions a b) -> (ys : Transitions b c) ->
      transitionCount (appendTransitions xs ys) = transitionCount xs + transitionCount ys
    countAppend NoTransitions ys = Refl
    countAppend (MoreTransitions _ xs) ys = cong S (countAppend xs ys)

    0 find : Maybe (OriginalForcedBody name key world error value nameEq right (blockBody oldRight)) ->
      Maybe (OriginalPairReselection name key world error value nameEq keyEq left right run old)
    find Nothing = Nothing
    find (Just grammar) = accept grammar (r234RecognizeDisposal nameEq keyEq right (forcedHistoryAtEnd [] (originalTailGrammar grammar))
      (traceAfterBlock oldRight) suffixAligned)
      where
        0 accept : (sourceBody : OriginalForcedBody name key world error value nameEq right (blockBody oldRight)) ->
          Maybe (OriginalDisposal name key world error value nameEq keyEq right (forcedHistoryAtEnd [] (originalTailGrammar sourceBody))
            (traceAfterBlock oldRight)) -> Maybe (OriginalPairReselection name key world error value nameEq keyEq left right run old)
        accept sourceBody Nothing = Nothing
        accept sourceBody (Just disposal) = Just (derive (r234DisposalConsequences disposal
          (installedAtTraceEnd (blockBodyInstalled oldRight))))
          where
            0 pack : (installed : InstalledTrace name key world error value nameEq keyEq right (r234DisposalPrefix disposal)) ->
              lookupFiber @{nameEq} (disposalRoot disposal) (registry (disposalMiddle disposal)) = Just (retireFiber (disposalResident disposal)) ->
              lookupFiber {name} {key} {value} {world} {error} @{nameEq} (disposalRoot disposal) (registry (disposalEnd disposal)) = Nothing ->
              transitionCount (traceAfterBlock oldRight) = S (S (transitionCount (disposalRest disposal))) ->
              ActorLifecycleOnly nameEq right (appendTransitions (blockBody oldRight) (r234DisposalPrefix disposal)) ->
              OriginalPairReselection name key world error value nameEq keyEq left right run old
            pack installed resident absent shrunk extended =
              case r233RetainOrderWhenGrowingRight oldLeft oldRight before (r234DisposalPrefix disposal) (disposalRest disposal)
                (disposalSplit disposal) installed extended of
                  (order ** gap) => MkOriginalPairReselection sourceBody disposal
                    (r233TwoBlockDecomposition run oldLeft
                      (rebuildLocatedWithControls oldRight (r234DisposalPrefix disposal) (disposalRest disposal) (disposalSplit disposal) installed extended)
                      distinct order (decomposedLifecycleCoverage old)) order
                    (cong transitionCount gap) Refl Refl (cong S (countAppend (blockBody oldRight) (r234DisposalPrefix disposal)))
                    resident absent shrunk

            0 derive : (InstalledTrace name key world error value nameEq keyEq right (r234DisposalPrefix disposal),
              lookupFiber @{nameEq} (disposalRoot disposal) (registry (disposalMiddle disposal)) = Just (retireFiber (disposalResident disposal)),
              lookupFiber {name} {key} {value} {world} {error} @{nameEq} (disposalRoot disposal) (registry (disposalEnd disposal)) = Nothing,
              transitionCount (traceAfterBlock oldRight) = S (S (transitionCount (disposalRest disposal)))) ->
              OriginalPairReselection name key world error value nameEq keyEq left right run old
            derive (installed, resident, absent, shrunk) = pack installed resident absent shrunk (r234AppendRecognizedDisposal sourceBody disposal resident)
