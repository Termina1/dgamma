module DGamma.L2R31QuietPrefix

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.EqOrd
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R7Classifier
import DGamma.L2R7ObservedAny
import DGamma.L2R13ForcedAnchor
import DGamma.L2R18ReleaseInterval
import DGamma.L2R21Episode
import DGamma.L2R22SelectedObservations
import DGamma.L2R23ChainWord
import DGamma.L2R23SelectedPhase
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R31EpisodeScan
import DGamma.L2R31CausalAnchor
import DGamma.L2R31TerminalCatalog
import DGamma.L2R31EpisodePhases
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| A syntactic restriction on the actual prefix words: roots, child
||| births, retirements and lifecycle actions remain allowed.
public export
nonRemoveLabel : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Bool
nonRemoveLabel (ORemove _) = False
nonRemoveLabel _ = True

||| A native window in a release-free prefix is empty for every reader and
||| component, as follows from its real labels rather than an empty catalog.
export
0 noRemoveWindow : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) -> (offset, budget : Nat) ->
  (pre : Transitions initial final) -> (0 silent : All (\a => nonRemoveLabel a = True) (chainWord pre)) ->
  nativeReleaseWindow ne ke comp offset budget pre = []
noRemoveWindow ne ke comp offset Z pre silent = Refl
noRemoveWindow ne ke comp offset (S budget) NoTransitions silent = Refl
noRemoveWindow {name} {key} {world} {error} {value} {initial} ne ke comp offset (S budget)
  (MoreTransitions (Fired sourceNe sourceKe action tag checked) rest) (allowed :: later) =
  rewrite quiet action allowed in noRemoveWindow ne ke comp (S offset) budget rest later
  where
    0 quiet : (lab : Action name key value world error) -> (0 safe : nonRemoveLabel lab = True) ->
      ownChildReleaseStep ne ke comp initial lab = False
    quiet (OInsert _ _ _) safe = Refl
    quiet (ORetire _) safe = Refl
    quiet (ORemove _) safe = absurd safe
    quiet (LBegin _) safe = Refl
    quiet (LAdvance _) safe = Refl
    quiet (LDivert _) safe = Refl
    quiet (LUnload _) safe = Refl
    quiet (LLeave _) safe = Refl

||| No inductively forced birth at/before the end of a genuinely remove-free
||| prefix: a candidate force yields an actual catalog seed, whose own scan
||| stays within the prefix and cannot contain any ORemove. The prefix may
||| already contain real, unforced root births.
export
0 noForcedThroughQuietCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {initial, cut, final : SystemState name key value world error} ->
  (pre : Transitions initial cut) -> (tail : Transitions cut final) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions pre tail)) ->
  (0 silent : All (\a => nonRemoveLabel a = True) (chainWord pre)) ->
  (ordinal : Nat) -> (0 early : LTE ordinal (transitionCount pre)) -> Not (ForcedOnTrace ne ke trail ordinal)
noForcedThroughQuietCut {name} {key} {world} {error} {value} ne ke pre tail trail silent ordinal early forced =
  rejectBasis (forcedSeedBasis forced)
  where
    0 rejectBasis : ForcedSeedBasis (\n => Elem n (map catalogOrdinal (scanRootCatalog 0 trail)))
      (\n => keyForcedOrdinal ne ke trail n = True) ordinal -> Void
    rejectBasis (MkForcedSeedBasis seed member forcedKey below) =
      rejectHit seed (transitive below early) (anyHitObserved
        (\entry => catalogOrdinal entry == seed && not (null (scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) trail)))
        (scanRootCatalog 0 trail) True forcedKey Refl)
      where
        0 rejectHit : (n : Nat) -> (0 before : LTE n (transitionCount pre)) ->
          AnyHit (\e => catalogOrdinal e == n && not (null (scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) trail)))
            (scanRootCatalog 0 trail) -> Void
        rejectHit n before (MkAnyHit e present good) =
          rejectEarly e (replace {p = \q => LTE q (transitionCount pre)} (sym (phaseNatEqual (catalogOrdinal e) n (fst tests))) before) (snd tests)
          where
            0 tests : ((catalogOrdinal e == n) = True,
              not (null (scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) trail)) = True)
            tests = acceptedConjunction (catalogOrdinal e == n)
              (not (null (scanReleaseOrdinals ne ke (catalogComponent e) 0 (catalogOrdinal e) trail))) good
            0 rejectEarly : (entry : RootCatalogEntry name key world error value) ->
              (0 under : LTE (catalogOrdinal entry) (transitionCount pre)) ->
              (0 hasHit : not (null (scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) trail)) = True) -> Void
            rejectEarly entry under hasHit = absurd (trans (sym (cong (not . null) empty)) hasHit)
              where
                0 empty : scanReleaseOrdinals ne ke (catalogComponent entry) 0 (catalogOrdinal entry) trail = []
                empty = trans (releaseScanFromWindow ne ke (catalogComponent entry) 0 (catalogOrdinal entry) trail)
                  (trans (releaseWindowOnPre ne ke (catalogComponent entry) 0 (catalogOrdinal entry) pre tail under)
                    (noRemoveWindow ne ke (catalogComponent entry) 0 (catalogOrdinal entry) pre silent))

||| The complete episode has one more physical step than its pre-release
||| word. This count includes all earlier births and lifecycle actions.
export
0 physicalLastEpisodeSlot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {comp : Component key value world error} ->
  {initial, boundary : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  transitionCount (episodePrefixTrace episode) = S (transitionCount (beforeEpisodeRelease episode))
physicalLastEpisodeSlot episode =
  trans (cong transitionCount (sym (appendTransitionsAssociative (priorToBegin episode)
    (MoreTransitions (beginTransition (checkedBegin episode)) (beforeRelease episode))
    (MoreTransitions (releaseEdge episode) NoTransitions))))
    (trans (releaseAppendCount (beforeEpisodeRelease episode) (MoreTransitions (releaseEdge episode) NoTransitions))
      (trans (sym (plusSuccRightSucc (transitionCount (beforeEpisodeRelease episode)) 0))
        (cong S (plusZeroRightNeutral (transitionCount (beforeEpisodeRelease episode))))))

||| On the narrower native domain with no ORemove before the designated
||| release, all strictly earlier ordinals are really unforced on the
||| whole reached tape. Earlier catalog roots are not assumed absent.
export
0 releasedEpisodeNoEarlierForce : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke roots boundary final) ->
  (0 silent : All (\a => nonRemoveLabel a = True) (chainWord (beforeEpisodeRelease episode))) ->
  (ordinal : Nat) -> (0 early : LT ordinal (transitionCount (episodePrefixTrace episode))) ->
  Not (ForcedOnTrace ne ke (routedEpisodeTrail ne ke owner comp episode route) ordinal)
releasedEpisodeNoEarlierForce {name} {key} {world} {error} {value} ne ke owner comp {initial} {final} episode route silent ordinal early =
  reject (routedEpisodeTrail ne ke owner comp episode route) split
  where
    0 pre : Transitions initial (beforeRemove episode)
    pre = beforeEpisodeRelease episode
    0 suffix : Transitions (beforeRemove episode) final
    suffix = MoreTransitions (releaseEdge episode) (rootRouteTrace route)
    0 split : appendTransitions pre suffix = appendTransitions (episodePrefixTrace episode) (rootRouteTrace route)
    split = trans (sym (appendTransitionsAssociative pre (MoreTransitions (releaseEdge episode) NoTransitions) (rootRouteTrace route)))
      (cong (\front => appendTransitions front (rootRouteTrace route))
        (appendTransitionsAssociative (priorToBegin episode)
          (MoreTransitions (beginTransition (checkedBegin episode)) (beforeRelease episode)) (MoreTransitions (releaseEdge episode) NoTransitions)))
    0 unSucc : {a, b : Nat} -> LT a (S b) -> LTE a b
    unSucc (LTESucc earlier) = earlier
    0 before : LTE ordinal (transitionCount pre)
    before = unSucc (replace {p = LT ordinal} (physicalLastEpisodeSlot episode) early)
    0 reject : {seen : Transitions initial final} ->
      (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value seen) ->
      (0 same : appendTransitions pre suffix = seen) -> Not (ForcedOnTrace ne ke trail ordinal)
    reject trail Refl = noForcedThroughQuietCut ne ke pre suffix trail silent ordinal before

||| Whole forced-phase family on the narrower single-final-release class:
||| a scanned member is actually in the earlier or terminal list. The
||| former case contradicts real forcing, the latter constructs the phase.
export
0 quietEpisodeForcedFamily : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, boundary, final : SystemState name key value world error} ->
  (episode : ReleaseEpisode name key world error value ne ke owner comp initial boundary) ->
  {roots : List (name, Component key value world error)} ->
  (route : RootRoute {name} {key} {world} {error} {value} ne ke ((seed, comp) :: roots) boundary final) ->
  (0 silent : All (\a => nonRemoveLabel a = True) (chainWord (beforeEpisodeRelease episode))) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 member : Elem entry (scanRootCatalog 0 (routedEpisodeTrail ne ke owner comp episode route))) ->
  (0 forced : ForcedOnTrace ne ke (routedEpisodeTrail ne ke owner comp episode route) (catalogOrdinal entry)) ->
  ForcedRootPhase name key world error value ne ke (routedEpisodeTrail ne ke owner comp episode route) entry
quietEpisodeForcedFamily {name} {key} {world} {error} {value} ne ke owner seed comp episode {roots} route silent entry member forced =
  case divide before afterCut (replace {p = Elem entry} exact member) of
    Left inside => void (releasedEpisodeNoEarlierForce ne ke owner comp episode route silent (catalogOrdinal entry)
      (catalogBirthBeforeEnd base entry inside) forced)
    Right inside => releasedRoutePhase ne ke owner seed comp episode route entry inside
  where
    0 base : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (episodePrefixTrace episode)
    base = stemTrail (scanReleasedEpisode ne ke owner comp episode)
    0 before : List (RootCatalogEntry name key world error value)
    before = scanRootCatalog 0 base
    0 afterCut : List (RootCatalogEntry name key world error value)
    afterCut = rootSpecCatalog (transitionCount (episodePrefixTrace episode)) ((seed, comp) :: roots)
    0 exact : scanRootCatalog 0 (routedEpisodeTrail ne ke owner comp episode route) = before ++ afterCut
    exact = trans (cong (scanRootCatalog 0) (routedEpisodeTrailEquation ne ke owner comp episode route))
      (rootRouteCatalogSplit ne ke comp base route)
    0 divide : (xs, ys : List (RootCatalogEntry name key world error value)) -> (0 joined : Elem entry (xs ++ ys)) ->
      Either (Elem entry xs) (Elem entry ys)
    divide [] ys joined = Right joined
    divide (_ :: xs) ys Here = Left Here
    divide (head :: xs) ys (There later) =
      case divide xs ys later of
        Left left => Left (There left)
        Right right => Right right
