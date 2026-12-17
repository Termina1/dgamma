module DGamma.L2R65ReturnedAttachedAttempt

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R53ReadySource
import DGamma.L2R53NativePublisher
import DGamma.L2R53TotalChecker
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFiveBase

import Data.Fin
import Data.List.Elem
import Data.Maybe
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R44SourceChoice
import DGamma.L2R53Publisher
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

import DGamma.L2R54ReturnedRootFive
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65TryReturnedEpisode

import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65RootEightCapital
import DGamma.L2R65TryRootEightCapital
import DGamma.L2R65ReturnedReleaseAttempt

%default total
%unbound_implicits off

||| On the original R54 returned publication, retain the guarded attempt
||| through actual Root8 insertion, earliest compatibility, and production
||| ATTACH membership. This does not claim that the Maybe is Just.
export
0 returnedAttachedAttempt :
  (returned : CanonicalReleaseReturn publishingReadySource **
   publisher : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned) **
    (normalizeCanonicalRelease publishingReadySource = Just returned,
     Maybe (episode : ReleasedEpisode (pubEnd publisher) (pubCell publisher) **
       born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
         (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
         (OInsert 8 Root (publishingRoot True)) OInsertTag ** RootEightCapital episode born)))
returnedAttachedAttempt = case returnedReleaseAttempt of
  (returned ** publisher ** (called, releaseAttempt)) =>
    (returned ** publisher ** (called, certify releaseAttempt))
  where
    0 certify : {published : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> Maybe (ReleasedEpisode published provider) ->
      Maybe (episode : ReleasedEpisode published provider **
        born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
          (MkSystemState (releaseWorld (released episode)) (deleteBinding @{fst fixtureDictionaries} 7 (releaseCells (released episode))))
          (OInsert 8 Root (publishingRoot True)) OInsertTag ** RootEightCapital episode born)
    certify Nothing = Nothing
    certify (Just episode) = case tryRootEightCapital episode of
      Nothing => Nothing
      Just (born ** checked) => Just (episode ** born ** checked)
