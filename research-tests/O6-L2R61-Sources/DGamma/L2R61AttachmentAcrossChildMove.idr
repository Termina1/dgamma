module DGamma.L2R61AttachmentAcrossChildMove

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

||| The actual returned Parent0 attached block remains on the moved
||| continuation. Final activity is read through the checked suffix;
||| the roster only proves there is no later Parent0 lifecycle action.
export
0 attachmentAcrossChildMove : (actual : CanonicalReleaseReturn publishingReadySource) ->
  {0 end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (moved : EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5,3,4]
    (canonicalDestination publishingReadySource actual) end) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0
    (appendTransitions (canonicalWhole publishingReadySource actual)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) moved))
attachmentAcrossChildMove actual moved = DPair.fst (attachEpisodeThroughLeafLife (fst fixtureDictionaries)
  (snd fixtureDictionaries) 0 (productionTailBlock (parentAttachmentOnReturn actual)) notAmong moved)
  where
    0 notAmong : Not (Elem (the Nat 0) [5,3,4])
    notAmong Here impossible
    notAmong (There Here) impossible
    notAmong (There (There Here)) impossible
    notAmong (There (There (There later))) = absurd later
