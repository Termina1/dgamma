module DGamma.L2R56ReturnedParentAttachment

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
import DGamma.L2R56ReturnedParentFrame

%default total
%unbound_implicits off

||| Attach the two genuine root births to the actual returned parent's
||| episode. The normalizer's own picked source leaf, shared key and
||| checked reordered route license the attachment; no fixed last actor.
export
0 parentAttachmentOnReturn : (actual : CanonicalReleaseReturn publishingReadySource) ->
  RootTailAttachment Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (canonicalWhole publishingReadySource actual)
parentAttachmentOnReturn (actor ** native) = case sourceBlocker native of
  (blocker ** (found, childProvides, rootProvides)) => attach blocker found childProvides rootProvides
  where
    0 ready : ReadyLeaf Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) 0 actor (registry (siblingState 10))
    ready = readyAtReleasePick (anchorOccurrence (computedWord native)) (sourceRoster publishingReadySource)

    0 peers : LeafRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (fst fixtureDictionaries) 0 (registry (siblingState 10)) (rankedActors (rankedPeers (computedWord native)))
    peers = reorderReadyRoster (rankProgram (rankedPeers (computedWord native)))
      (remainingReadyRoster (anchorOccurrence (computedWord native)) (sourceRoster publishingReadySource))

    0 fresh : Not (Elem actor (rankedActors (rankedPeers (computedWord native))))
    fresh present = pickedMissingChosen (anchorOccurrence (computedWord native))
      (rosterDistinctWord (sourceRoster publishingReadySource))
      (originalOrderMember (rankProgram (rankedPeers (computedWord native))) present)

    0 attach : (blocker : Fiber Nat Bool (\_ => Unit) Unit String) ->
      (0 found : lookupFiber @{fst fixtureDictionaries} actor (registry (siblingState 10)) = Just blocker) ->
      (0 childProvides : Elem (blockedKey native) (dependencies (componentProvisions (fiberComponent blocker)))) ->
      (0 rootProvides : Elem (blockedKey native) (dependencies (componentProvisions (publishingRoot True)))) ->
      RootTailAttachment Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0
        (canonicalWhole publishingReadySource (actor ** native))
    attach blocker found childProvides rootProvides = attachRoutedLastLeaf
      (fst fixtureDictionaries) (snd fixtureDictionaries) 0 actor 4 (publishingRoot True) () (registry (siblingState 10))
      (rankedActors (rankedPeers (computedWord native))) siblingParentStem ready peers fresh (blockedKey native)
      (replace {p = \cell => Elem (blockedKey native) (dependencies (componentProvisions (fiberComponent cell)))}
        (justInjective (trans (sym found) (leafFound ready))) childProvides)
      rootProvides (reorderedRoute (nativeReturn native))
      (fst (activeInstalledAtFromCell (fst fixtureDictionaries) 0
        (canonicalDestination publishingReadySource (actor ** native)) (siblingFrame 3)
        (returnedParentAtReleaseEnd (actor ** native)) Refl))
