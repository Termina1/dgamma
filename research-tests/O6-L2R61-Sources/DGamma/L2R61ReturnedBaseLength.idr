module DGamma.L2R61ReturnedBaseLength

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R44CanonicalRun
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R59PlaceSecondRoutedRoot
import DGamma.L2R60ReturnedPreRootPhysicalCut
import DGamma.L2R61FirstRoutedBirth
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import Data.Fin
import Data.List.Elem
import Data.Maybe
import DGamma.L2R16AnchorStates
import DGamma.L2R30RoutedReleaseEpisode
import Data.List.Quantifiers
import Data.Nat
import Decidable.Decidable
import DGamma.L2R30LeafFrames
import DGamma.L2R41ReleaseScript
import DGamma.L2R42NormalWord
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Anchor
import DGamma.L2R45Source
import DGamma.L2R53ReplaceRootSuffix
import DGamma.L2R18ReleaseInterval

%default total
%unbound_implicits off

||| The canonical returned base's actual length is its pre-root cut
||| followed by both native ordered input edges, not an anchor ordinal.
export
0 returnedBaseLength : (actual : CanonicalReleaseReturn publishingReadySource) ->
  transitionCount (canonicalWhole publishingReadySource actual) = 14
returnedBaseLength actual = case returnedPreRootPhysicalCut actual of
  (cut ** prior ** roots ** (same, count)) => trans (cong transitionCount same)
    (trans (releaseAppendCount prior (rootRouteTrace roots))
      (trans (cong (transitionCount prior +) (rootsLength (fst fixtureDictionaries) (snd fixtureDictionaries) roots)) (cong (+ 2) count)))
  where
    0 rootsLength : {name, key, world, error : Type} -> {value : key -> Type} ->
      (ne : DecEq name) -> (ke : DecEq key) -> {first, last : SystemState name key value world error} ->
      {items : List (name, Component key value world error)} ->
      (route : RootRoute {name} {key} {world} {error} {value} ne ke items first last) ->
      transitionCount (rootRouteTrace route) = length items
    rootsLength ne ke RootsDone = Refl
    rootsLength ne ke (RootStep _ _ _ further) = cong S (rootsLength ne ke further)
