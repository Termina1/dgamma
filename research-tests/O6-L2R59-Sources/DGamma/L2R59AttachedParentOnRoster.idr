module DGamma.L2R59AttachedParentOnRoster

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R33LeafBlocks
import DGamma.L2R47Order

import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R30RoutedReleaseEpisode
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R39CellReadback
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R41ReleaseScript
import DGamma.L2R42Distinct
import DGamma.L2R42NormalWord
import DGamma.L2R42Normalize
import DGamma.L2R42RosterOrder
import DGamma.L2R44CanonicalRun
import DGamma.L2R53Publisher
import DGamma.L2R53ReadySource
import DGamma.L2R32ReleasePhaseFrame
import DGamma.L2R23ChainWord
import DGamma.L2R31QuietPrefix
import DGamma.L2R34Release
import DGamma.L2R42Anchor
import DGamma.L2R45Source
import Data.List.Quantifiers
import Data.Nat
import DGamma.L2R35LeafSuffix
import DGamma.L2R39ExtendedWindow
import DGamma.L2R39LeafBlock
import DGamma.L2R53NativePublisher
import DGamma.L2R56ReturnedParentAttachment
import DGamma.L2R57ChildLife
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R59AttachEpisodeThroughLeafLife


%default total
%unbound_implicits off

||| Put the original attached Parent0 block, including its unchanged
||| forced-root body, on the full checked publisher/child schedule.
||| The final-activity field is computed from checked rows; the roster
||| is used only to exclude later Parent0 lifecycle, not as the phase.
export
0 attachParentThroughPublisherRoster : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0
    (appendTransitions (canonicalWhole publishingReadySource actual)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster firstLife secondLife life)))
attachParentThroughPublisherRoster actual firstLife secondLife life =
  onAttached {past = canonicalWhole publishingReadySource actual}
    (parentAttachmentOnReturn actual) firstLife secondLife life
  where
    0 notAmong : Not (Elem (the Nat 0) [5,4,3])
    notAmong Here impossible
    notAmong (There Here) impossible
    notAmong (There (There Here)) impossible
    notAmong (There (There (There later))) = absurd later

    0 onAttached : {0 cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
      {0 past : Transitions (siblingState 0) cut} ->
      (attachment : RootTailAttachment Nat Bool Unit String (\_ => Unit)
        (fst fixtureDictionaries) (snd fixtureDictionaries) 0 past) ->
      (first : PublishedRootLife 5 False cut) -> (second : PublishedRootLife 4 True (pubEnd first)) ->
      (child : ChildThreeLife (pubEnd second)) ->
      LocatedOpenEpisodeBlock Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0
        (appendTransitions past (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
          (publisherChildLeafRoster first second child)))
    onAttached attachment first second child =
      DPair.fst (attachEpisodeThroughLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0
        (productionTailBlock attachment) notAmong (publisherChildLeafRoster first second child))
