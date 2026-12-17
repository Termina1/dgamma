module DGamma.L2R56ReturnedParentWindow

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

%default total
%unbound_implicits off

||| The returned parent's attached episode stays intact. The literal two
||| publisher lives extend only its post-window and preserve its active
||| source cell. No Child3 life or whole-tape actor completeness is assumed.
export
0 parentWindowAfterPublishers : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  LocatedOpenEpisodeBlock Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) 0
    (appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual)
      (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
parentWindowAfterPublishers actual firstLife secondLife = extendLocatedWindow
  (productionTailBlock (parentAttachmentOnReturn actual)) (appendTransitions fiveTrace fourTrace)
  (sym (appendTransitionsAssociative (canonicalWhole publishingReadySource actual) fiveTrace fourTrace))
  (appendNoActorLife
    (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0
      (noActorInOnly notFive) (publisherSingleton 5 firstLife))
    (noOutsideLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) 0
      (noActorInOnly notFour) (publisherSingleton 4 secondLife)))
  (fst (activeInstalledAtFromCell (fst fixtureDictionaries) 0 (pubEnd secondLife) (siblingFrame 3)
    (trans (foreignAcrossPublishers 0 notFive notFour firstLife secondLife) (returnedParentAtReleaseEnd actual)) Refl))
  where
    0 fiveTrace : Transitions (canonicalDestination publishingReadySource actual) (pubEnd firstLife)
    fiveTrace = rootFivePublicationTape firstLife

    0 fourTrace : Transitions (pubEnd firstLife) (pubEnd secondLife)
    fourTrace = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)

    0 notFive : Not (the Nat 0 = 5)
    notFive Refl impossible

    0 notFour : Not (the Nat 0 = 4)
    notFour Refl impossible
