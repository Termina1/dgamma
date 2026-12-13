module DGamma.L2R57ReturnedCut

import Data.DPair
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30SourceReleaseTail
import DGamma.L2R33LeafBlocks
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R39CellReadback
import DGamma.L2R39ExtendedWindow
import DGamma.L2R39LeafBlock
import DGamma.L2R44CanonicalRun
import DGamma.L2R47Route
import DGamma.L2R53NativePublisher
import DGamma.L2R53ReadySource
import DGamma.L2R53Publisher
import DGamma.L2R39ParentStem
import DGamma.L2R41ReleaseInterpreter
import DGamma.L2R42Normalize
import DGamma.L2R44SourceChoice
import DGamma.L2R27Program
import DGamma.L2R34Protocol
import DGamma.L2R54PublicationTape
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56PublisherForeignPair
import DGamma.L2R56ReturnedParentFrame
import DGamma.L2R56ReturnedParentAttachment

import DGamma.L2R47Order
import DGamma.L2R57ExtendedCut

%default total
%unbound_implicits off

||| Construct the returned parent extension and read its dependent
||| through-cut in one operation. This consumes the real attached base
||| and the actual publisher lives, preserving their precise splice.
export
0 returnedParentExtension : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (parent : LocatedOpenEpisodeBlock Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries) 0
    (appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual)
      (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife))) **
    windowThroughCut {first = siblingState 0} {end = pubEnd secondLife} parent =
    windowThroughCut {first = siblingState 0} {end = canonicalDestination publishingReadySource actual}
      (productionTailBlock (parentAttachmentOnReturn actual)))
returnedParentExtension actual firstLife secondLife =
  (extendLocatedWindow base extra exact foreignLife parentActive **
    extendedWindowThroughCut base extra exact foreignLife parentActive)
  where
    0 fiveTrace : Transitions (canonicalDestination publishingReadySource actual) (pubEnd firstLife)
    fiveTrace = rootFivePublicationTape firstLife

    0 fourTrace : Transitions (pubEnd firstLife) (pubEnd secondLife)
    fourTrace = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)

    0 notFive : Not (the Nat 0 = 5)
    notFive Refl impossible

    0 notFour : Not (the Nat 0 = 4)
    notFour Refl impossible

    0 base : LocatedOpenEpisodeBlock Nat Bool Unit String (\_ => Unit)
      (fst fixtureDictionaries) (snd fixtureDictionaries) 0 (canonicalWhole publishingReadySource actual)
    base = productionTailBlock (parentAttachmentOnReturn actual)

    0 extra : Transitions (canonicalDestination publishingReadySource actual) (pubEnd secondLife)
    extra = appendTransitions fiveTrace fourTrace

    0 exact : appendTransitions (canonicalWhole publishingReadySource actual) extra =
      appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual) fiveTrace) fourTrace
    exact = sym (appendTransitionsAssociative (canonicalWhole publishingReadySource actual) fiveTrace fourTrace)

    0 foreignLife : NoLifecycleBy 0 extra
    foreignLife = appendNoActorLife
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0
        (noActorInOnly notFive) (publisherSingleton 5 firstLife))
      (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0
        (noActorInOnly notFour) (publisherSingleton 4 secondLife))

    0 parentActive : supportedActiveAt @{fst fixtureDictionaries} 0 (pubEnd secondLife) = True
    parentActive = fst (activeInstalledAtFromCell (fst fixtureDictionaries) 0 (pubEnd secondLife) (siblingFrame 3)
      (trans (foreignAcrossPublishers 0 notFive notFour firstLife secondLife) (returnedParentAtReleaseEnd actual)) Refl)
