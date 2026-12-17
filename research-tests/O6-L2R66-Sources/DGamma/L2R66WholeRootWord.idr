module DGamma.L2R66WholeRootWord

import Data.DPair
import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource

import DGamma.L2R53NativePublisher
import DGamma.Metatheory
import DGamma.L2R54PublicationTape
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ArrivalTape

import DGamma.L2R41ReleasePhase
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R66ReturnedArrivalPrefix

import DGamma.L2R65RootEightTape
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66WholeEightPrefix

import Data.List.Elem
import DGamma.CP3
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R65YieldingOwner
import DGamma.L2R66WholeAttachmentTape
import DGamma.L2R66RootBirthNames
import DGamma.L2R66RootBirthAppend

%default total
%unbound_implicits off

||| All root birth names on this actual whole trace, in physical order.
||| This finite coverage result does not certify their forced phases.
export
0 wholeRootWord : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  rootBirthNames (wholeAttachmentTape returned life positive) = [0,4,5,6,8]
wholeRootWord returned life positive =
  readAppend (wholeEightPrefix returned life episode) (rootEightTape (rootEight positive)) [0,4,5,6] [8] prefixWord Refl
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    Cells : Type
    Cells = Registry Nat Bool (\_ => Unit) Unit String

    0 episode : ReleasedEpisode (pubEnd life) (pubCell life)
    episode = releasedEpisode positive

    0 readAppend : {0 a, b, c : St} -> (left : Transitions a b) -> (right : Transitions b c) ->
      (xs, ys : List Nat) -> (0 readLeft : rootBirthNames left = xs) -> (0 readRight : rootBirthNames right = ys) ->
      rootBirthNames (appendTransitions left right) = xs ++ ys
    readAppend left right xs ys readLeft readRight = trans (rootBirthAppend left right)
      (trans (cong (\seen => seen ++ rootBirthNames right) readLeft) (cong (xs ++) readRight))

    0 rootsWord : {old, end : St} -> (roots : List (Nat, Component Bool (\_ => Unit) Unit String)) ->
      (route : RootRoute (fst fixtureDictionaries) (snd fixtureDictionaries) roots old end) ->
      rootBirthNames (rootRouteTrace route) = map fst roots
    rootsWord [] route = onRootsEnd (\_, seen => rootBirthNames (rootRouteTrace seen) = []) route Refl
    rootsWord ((actor, comp) :: rest) route = onRootHead
      (\seen => rootBirthNames (rootRouteTrace seen) = actor :: map fst rest) route
      (\_, _, next => cong (actor ::) (rootsWord rest next))

    0 releaseWord : {source : Cells} -> {end : St} -> {roots : List (Nat, Component Bool (\_ => Unit) Unit String)} ->
      (word : List Nat) -> (route : ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () source word roots end) ->
      rootBirthNames (releaseRouteTrace route) = map fst roots
    releaseWord {roots} [] route = onReleaseBoundary
      (\seen => rootBirthNames (releaseRouteTrace seen) = map fst roots) route (rootsWord roots)
    releaseWord {roots} (actor :: rest) route = onReleaseHead
      (\seen => rootBirthNames (releaseRouteTrace seen) = map fst roots) route (\_, next => releaseWord rest next)

    0 baseWord : (r : CanonicalReleaseReturn publishingReadySource) ->
      rootBirthNames (canonicalWhole publishingReadySource r) = [0,4,5]
    baseWord (_ ** actual) = readAppend (ownerRosterTape siblingParentStem) (releaseRouteTrace (reorderedRoute (nativeReturn actual)))
      [0] [4,5] (trans (cong rootBirthNames parentStemAsPrefix) Refl) (releaseWord _ (reorderedRoute (nativeReturn actual)))

    0 removesOnly : {source : Cells} -> {ambient : Unit} -> {end : St} ->
      {roots : List (Nat, Component Bool (\_ => Unit) Unit String)} -> (word : List Nat) ->
      (route : ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) ambient source word roots end) ->
      rootBirthNames (nativeRemovalPrefix route) = []
    removesOnly [] route = onReleaseBoundary (\seen => rootBirthNames (nativeRemovalPrefix seen) = []) route (\_ => Refl)
    removesOnly (actor :: rest) route = onReleaseHead
      (\seen => rootBirthNames (nativeRemovalPrefix seen) = []) route (\_, next => removesOnly rest next)

    0 priorWord : rootBirthNames (returnedArrivalPrefix returned life (arrival episode)) = [0,4,5,6]
    priorWord = readAppend (canonicalWhole publishingReadySource returned)
      (appendTransitions (rootFivePublicationTape life) (arrivalTape (arrival episode))) [0,4,5] [6] (baseWord returned) Refl

    0 lead : Transitions (ownerBorn (arrival episode))
      (the St (MkSystemState (releaseWorld (released episode)) (releaseCells (released episode))))
    lead = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 6) LBeginTag
      (earlyApplicationChecked (opening episode))) (childReleaseLead episode)

    0 prefixWord : rootBirthNames (wholeEightPrefix returned life episode) = [0,4,5,6]
    prefixWord = trans (readAppend (appendTransitions (returnedArrivalPrefix returned life (arrival episode)) lead)
      (nativeRemovalPrefix (childRoute (released episode))) [0,4,5,6] []
      (readAppend (returnedArrivalPrefix returned life (arrival episode)) lead [0,4,5,6] [] priorWord Refl)
      (removesOnly [7] (childRoute (released episode)))) Refl
