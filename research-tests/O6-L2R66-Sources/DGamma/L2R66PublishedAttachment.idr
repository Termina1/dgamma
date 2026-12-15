module DGamma.L2R66PublishedAttachment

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
import DGamma.L2R66PublishedChildRelease
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66AttachReturnedEpisode

%default total
%unbound_implicits off

||| Closed positive Root8 ATTACH on the authentic R54 publisher. The
||| stored equality is still the authentic successful R54 call, not a
||| claimed result of the original R65 returnedAttachedAttempt.
export
0 publishedAttachment :
  (returned : CanonicalReleaseReturn publishingReadySource **
    publisher : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned) **
    (normalizeCanonicalRelease publishingReadySource = Just returned,
      PositiveAttachment (pubEnd publisher) (pubCell publisher)))
publishedAttachment = case publishedChildRelease of
  (returned ** publisher ** (called, episode)) => (returned ** publisher ** (called, attachReturnedEpisode returned publisher episode))
