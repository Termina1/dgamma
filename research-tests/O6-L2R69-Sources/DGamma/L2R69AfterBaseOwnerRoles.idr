module DGamma.L2R69AfterBaseOwnerRoles

import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R18ReleaseInterval
import DGamma.L2R23ChainWord
import DGamma.L2R26WordBirth
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R31QuietPrefix
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32ProductionCut
import DGamma.L2R34Native
import DGamma.L2R34Protocol
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleasePhase
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Anchor
import DGamma.L2R42NormalWord
import DGamma.L2R42Normalize
import DGamma.L2R44CanonicalRun
import DGamma.L2R44SourceChoice
import DGamma.L2R45Source
import DGamma.L2R4OrdinalObservation
import DGamma.L2R53BaseTotal
import DGamma.L2R53CanonicalCall
import DGamma.L2R53NativePublisher
import DGamma.L2R53PrefixTotal
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R53ReleaseTotal
import DGamma.L2R53TotalChecker
import DGamma.L2R54CheckedRootFive
import DGamma.L2R54LastRoot
import DGamma.L2R54PublicationTape
import DGamma.L2R54ReturnedRootFive
import DGamma.L2R54ReturnedRootFiveBase
import DGamma.L2R5RootCatalog
import DGamma.L2R60NativeRemovalPrefix
import DGamma.L2R65ArrivalTape
import DGamma.L2R65AttachedBodyTape
import DGamma.L2R65ChildBirth
import DGamma.L2R65ChildRelease
import DGamma.L2R65ChildReleaseLead
import DGamma.L2R65FreshRootHistory
import DGamma.L2R65OwnerArrival
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R65RootEightTape
import DGamma.L2R65YieldingOwner
import DGamma.L2R66AttachReturnedEpisode
import DGamma.L2R66PositiveAttachment
import DGamma.L2R66PublishedAttachment
import DGamma.L2R66PublishedChildRelease
import DGamma.L2R66ReleaseTrueFree
import DGamma.L2R66ReturnedArrivalPrefix
import DGamma.L2R66WholeAttachmentTape
import DGamma.L2R66WholeBlockSplit
import DGamma.L2R66WholeEightBarrier
import DGamma.L2R66WholeEightEarliest
import DGamma.L2R66WholeEightMember
import DGamma.L2R66WholeEightOccurrence
import DGamma.L2R66WholeEightPrefix
import DGamma.L2R67AfterBaseCatalog
import DGamma.L2R67BeforeChildSeven
import DGamma.L2R67LocateSingletonRemoval
import DGamma.L2R67OpenedSixPrefix
import DGamma.L2R67SingletonRemoval
import DGamma.L2R67WholeAfterBase
import DGamma.L2R69OwnerActionRole
import DGamma.L2R6ForcedScan
import DGamma.L2R6Phase
import DGamma.Metatheory
import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Genuine roles after the returned base: Root5's publication, two old
||| root controls, Root6, owner6's life, Child7's actions and Root8.
export
0 afterBaseOwnerRoles : (returned : CanonicalReleaseReturn publishingReadySource) ->
  (life : PublishedRootLife 5 False (canonicalDestination publishingReadySource returned)) ->
  (positive : PositiveAttachment (pubEnd life) (pubCell life)) ->
  map ownerActionRole (chainWord (wholeAfterBase returned life positive)) =
    [Just (Right 5), Just (Right 5), Nothing, Nothing, Just (Left 6), Just (Right 6),
     Nothing, Just (Right 6), Nothing, Nothing, Just (Left 8)]
afterBaseOwnerRoles returned life positive = cong
  ([Just (Right 5), Just (Right 5), Nothing, Nothing, Just (Left 6), Just (Right 6), Nothing, Just (Right 6), Nothing] ++)
  (lastRoles (nativeRemovalPrefix (childRoute (released episode))) (rootEightTape (rootEight positive))
    (singletonRemoval (childRoute (released episode))) Refl)
  where
    St : Type
    St = SystemState Nat Bool (\_ => Unit) Unit String

    0 episode : ReleasedEpisode (pubEnd life) (pubCell life)
    episode = releasedEpisode positive

    0 lastRoles : {a, b, c : St} -> (remove : Transitions a b) -> (tail : Transitions b c) ->
      (stamp : Transition a b ** (transitionAction stamp = ORemove 7, remove = MoreTransitions stamp NoTransitions)) ->
      (0 tailRead : map ownerActionRole (chainWord tail) = [Just (Left 8)]) ->
      map ownerActionRole (chainWord (appendTransitions remove tail)) = [Nothing, Just (Left 8)]
    lastRoles remove tail (Fired ne ke action tag checked ** (label, exact)) tailRead =
      trans (cong (\run => map ownerActionRole (chainWord (appendTransitions run tail))) exact)
        (trans (cong (\act => ownerActionRole act :: map ownerActionRole (chainWord tail)) label)
          (cong (Nothing ::) tailRead))
