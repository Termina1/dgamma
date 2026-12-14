module DGamma.L2R62ReturnedForeignRootTiming

import Data.DPair
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4DeletionPremiseSplit
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R35LeafSuffix
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R53NativePublisher
import DGamma.L2R53TotalChecker
import DGamma.L2R56FourFrame
import DGamma.L2R57ChildLife
import DGamma.L2R57ChildFrame
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R60PublisherLifeForeignCell
import DGamma.L2R61ReturnedRosterExchange
import DGamma.L2R39ParentStem
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase
import Data.Fin
import Data.List.Elem
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R44SourceChoice
import DGamma.L2R53CanonicalCall
import DGamma.L2R53BaseTotal
import DGamma.L2R54LastRoot
import Data.List.Quantifiers
import DGamma.L2R23ChainWord
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Native
import DGamma.L2R53ReleaseTotal
import DGamma.L2R53PrefixTotal
import Data.Nat
import Decidable.Decidable
import DGamma.L2R30LeafFrames
import DGamma.L2R41ReleaseScript
import DGamma.L2R42NormalWord
import DGamma.L2R41ReleasePhase
import DGamma.L2R42Anchor
import DGamma.L2R45Source
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56CheckedFour
import DGamma.L2R56FiveRetention
import DGamma.L2R56ReturnedPublishers
import DGamma.L2R57ActualChildLife
import DGamma.L2R58PublisherChildTape
import DGamma.L2R60PublisherStageRead
import DGamma.L2R60RoutedPublisherReads
import DGamma.L2R60WholeReleasePrefixCut
import DGamma.L2R34Release
import DGamma.L2R53ReplaceRootSuffix
import DGamma.CP4RuntimeBindings
import DGamma.L2R60CheckedPhasedLifeMotion
import DGamma.L2R62NativeLifecycleOwners
import DGamma.L2R62NativeLifecycleOwnersAppend
import DGamma.L2R62RouteLifecycleOwnersEmpty
import DGamma.L2R33ActivationPlacement
import DGamma.L2R35AppendedRootPlacement
import DGamma.L2R58PublisherBirthBeforeOwnLife
import DGamma.L2R62ReturnedBaseLifecycleWord
import DGamma.L2R62NoLifecycleFromOwnerWord

%default total
%unbound_implicits off

||| On the authentic returned base and a checked leaf suffix, EVERY
||| non-Parent0 root birth precedes every own lifecycle occurrence.
||| Root inserts cannot be in the suffix, and the complete native base
||| owner word excludes all such owners, independently of selected cuts.
export
0 returnedForeignRootTiming : (actual : CanonicalReleaseReturn publishingReadySource) ->
  {0 roster : List Nat} -> {0 end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) roster
    (canonicalDestination publishingReadySource actual) end) ->
  (root : Nat) -> (0 foreign : Not (root = 0)) -> {0 comp : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) (appendTransitions (canonicalWhole publishingReadySource actual)
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))) ->
  {0 action : Action Nat Bool (\_ => Unit) Unit String} ->
  (hit : LocatedActionOccurrence action (appendTransitions (canonicalWhole publishingReadySource actual)
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life))) ->
  (0 isLife : isLifecycleAction action = True) -> (0 owns : actionOwner action = root) ->
  LT (locatedActionOrdinal birth) (locatedActionOrdinal hit)
returnedForeignRootTiming actual life root foreign birth hit isLife owns = publisherBirthBeforeOwnLifeAtCut
  (canonicalWhole publishingReadySource actual) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) life)
  (noLifecycleFromOwnerWord root (canonicalWhole publishingReadySource actual) noInBase) birth
  (prefixLocationBound birth (rootBeforeLeafTail (fst fixtureDictionaries) (snd fixtureDictionaries)
    (canonicalWhole publishingReadySource actual) life birth)) hit isLife owns
  where
    0 onlyZero : (points : List Nat) -> Elem root points -> (0 zeroes : All (\x => x = 0) points) -> root = 0
    onlyZero (_ :: _) Here (eq :: _) = eq
    onlyZero (_ :: later) (There there) (_ :: equal) = onlyZero later there equal

    0 noInBase : Not (Elem root (nativeLifecycleOwners (canonicalWhole publishingReadySource actual)))
    noInBase seen = foreign (onlyZero [0,0,0,0] (replace {p = Elem root} (returnedBaseLifecycleWord actual) seen)
      (Refl :: Refl :: Refl :: Refl :: []))
