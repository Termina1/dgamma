module DGamma.L2R32WholeForcedFamily

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.L2R21Episode
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RootRouteEvidence
import DGamma.L2R31CausalAnchor
import DGamma.L2R31EpisodeScan
import DGamma.L2R31EpisodePhases
import DGamma.L2R31QuietPrefix
import DGamma.L2R32PrefixCausality
import DGamma.L2R32PrefixPhase
import DGamma.L2R32RemovalCatalog
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ReleasePhaseFrame
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift tail phases from the actual native episode. Only literal split
||| equality transports the run index. No endpoint or label-only cast.
export
0 reachedFrameTailPhase : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {initial, final : SystemState name key value world error} -> {whole : Transitions initial final} ->
  {roots : List (name, Component key value world error)} -> {anchor : Nat} ->
  (frame : RoutedReleasePhaseFrame name key world error value ne ke owner seed comp roots whole anchor) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value whole) ->
  (entry : RootCatalogEntry name key world error value) -> (0 inTail : Elem entry (rootSpecCatalog anchor ((seed, comp) :: roots))) ->
  ForcedRootPhase name key world error value ne ke full entry
reachedFrameTailPhase {name} {key} {world} {error} {value} ne ke owner seed comp {initial} {final} {whole} {roots} {anchor} frame full entry inTail =
  replace {p = \tape => ForcedRootPhase name key world error value ne ke tape entry} (sym (nativeResearchTapeExact full))
    (replace {p = \run => ForcedRootPhase name key world error value ne ke (nativeTrailOfChain run) entry} (reachedSplit frame)
      (replace {p = \tape => ForcedRootPhase name key world error value ne ke tape entry}
        (nativeResearchTapeExact (routedEpisodeTrail ne ke owner comp (reachedEpisode frame) (reachedRoots frame)))
        (releasedRoutePhase ne ke owner seed comp (reachedEpisode frame) (reachedRoots frame) entry
          (replace {p = \n => Elem entry (rootSpecCatalog n ((seed, comp) :: roots))} (sym (reachedCut frame)) inTail))))

||| Whole structural phase family: the SOURCE needs independent phases
||| only for roots already in the authentic common prefix. Arbitrarily
||| many sibling releases may occur afterwards, but no birth lies in them.
export
0 wholeReleasePhaseFromPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {ambient : world} -> {source : Registry name key value world error} ->
  {initial, final : SystemState name key value world error} -> {children : List name} -> {roots : List (name, Component key value world error)} ->
  (common : Transitions initial (MkSystemState ambient source)) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children ((seed, comp) :: roots) final) ->
  (frame : RoutedReleasePhaseFrame name key world error value ne ke owner seed comp roots (appendTransitions common (releaseRouteTrace route))
    (transitionCount common + length children)) ->
  (0 before : (entry : RootCatalogEntry name key world error value) ->
    (0 member : Elem entry (scanRootCatalog 0 (nativeTrailOfChain common))) ->
    (0 forced : ForcedOnTrace ne ke (nativeTrailOfChain common) (catalogOrdinal entry)) ->
    ForcedRootPhase name key world error value ne ke (nativeTrailOfChain common) entry) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions common (releaseRouteTrace route))) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (scanRootCatalog 0 full)) ->
  (0 forced : ForcedOnTrace ne ke full (catalogOrdinal entry)) -> ForcedRootPhase name key world error value ne ke full entry
wholeReleasePhaseFromPrefix {name} {key} {world} {error} {value} ne ke owner seed comp {children} {roots} common route frame before full entry member forced =
  case divide (scanRootCatalog 0 (nativeTrailOfChain common)) (rootSpecCatalog (transitionCount common + length children) ((seed, comp) :: roots))
    (replace {p = Elem entry} (nativeCatalogForReleaseSchedule ne ke comp common route full) member) of
    Left early => appendAuthenticPrefixPhase ne ke (nativeTrailOfChain common) (nativeTrailOfChain (releaseRouteTrace route)) full entry early
      (before entry early (fst (nativePrefixForceAgreement ne ke comp (nativeTrailOfChain common) (nativeTrailOfChain (releaseRouteTrace route)) full
        (catalogOrdinal entry) (catalogBirthBeforeEnd (nativeTrailOfChain common) entry early)) forced))
    Right late => reachedFrameTailPhase ne ke owner seed comp frame full entry late
  where
    0 divide : (xs, ys : List (RootCatalogEntry name key world error value)) -> (0 joined : Elem entry (xs ++ ys)) -> Either (Elem entry xs) (Elem entry ys)
    divide [] ys joined = Right joined
    divide (_ :: xs) ys Here = Left Here
    divide (_ :: xs) ys (There later) = case divide xs ys later of
      Left left => Left (There left)
      Right right => Right right

||| Remove-free source prefix is an inhabited source class. This proof
||| does not constrain any native sibling Remove after the roster cut.
export
0 noForcedOnQuietNativePrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {initial, final : SystemState name key value world error} ->
  (common : Transitions initial final) ->
  (0 beforeRoster : All (\a => nonRemoveLabel a = True) (chainWord common)) ->
  (ordinal : Nat) -> (0 early : LTE ordinal (transitionCount common)) ->
  Not (ForcedOnTrace ne ke (nativeTrailOfChain common) ordinal)
noForcedOnQuietNativePrefix ne ke common beforeRoster ordinal early forced =
  noForcedThroughQuietCut ne ke common NoTransitions (nativeTrailOfChain (appendTransitions common NoTransitions)) beforeRoster ordinal early
    (replace {p = \run => ForcedOnTrace ne ke (nativeTrailOfChain run) ordinal}
      (sym (appendNoTransitionsRight common)) forced)

||| Whole-family producer on the useful quiet-before-roster subclass. Old
||| roots do not have to be absent, and no removal AFTER the roster cut is
||| excluded. The family is on the checked reached tape, not a rescan oracle.
export
0 quietRosterWholePhase : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, seed : name) -> (comp : Component key value world error) ->
  {ambient : world} -> {source : Registry name key value world error} ->
  {initial, final : SystemState name key value world error} -> {children : List name} -> {roots : List (name, Component key value world error)} ->
  (common : Transitions initial (MkSystemState ambient source)) ->
  (route : ReleaseRoute {name} {key} {world} {error} {value} ne ke ambient source children ((seed, comp) :: roots) final) ->
  (frame : RoutedReleasePhaseFrame name key world error value ne ke owner seed comp roots (appendTransitions common (releaseRouteTrace route))
    (transitionCount common + length children)) ->
  (0 beforeRoster : All (\a => nonRemoveLabel a = True) (chainWord common)) ->
  (full : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value (appendTransitions common (releaseRouteTrace route))) ->
  (entry : RootCatalogEntry name key world error value) -> (0 member : Elem entry (scanRootCatalog 0 full)) ->
  (0 forced : ForcedOnTrace ne ke full (catalogOrdinal entry)) -> ForcedRootPhase name key world error value ne ke full entry
quietRosterWholePhase ne ke owner seed comp common route frame beforeRoster =
  wholeReleasePhaseFromPrefix ne ke owner seed comp common route frame
    (\entry, member, forced => void (noForcedOnQuietNativePrefix ne ke common beforeRoster (catalogOrdinal entry)
      (lteSuccLeft (catalogBirthBeforeEnd (nativeTrailOfChain common) entry member)) forced))
