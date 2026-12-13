module DGamma.L2R58PublisherChildTape

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R35LeafSuffix
import DGamma.L2R44CanonicalRun
import DGamma.L2R53NativePublisher
import DGamma.L2R53ReadySource
import DGamma.L2R54PublicationTape
import DGamma.L2R56PublisherSingleton
import DGamma.L2R57ChildLife
import DGamma.L2R58PublisherChildRoster

import DGamma.L2R39ExtendedWindow
import DGamma.L2R48BoundWindows
import Data.Fin
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Decidable
import DGamma.L2R16AnchorStates
import DGamma.L2R34Native
import DGamma.L2R39ParentStem
import DGamma.L2R42Normalize
import DGamma.L2R44SourceChoice
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R56PublisherWindows

%default total
%unbound_implicits off

||| The classifier-friendly single checked lifecycle suffix is the same
||| actual long tape as the left-associated window computations.
export
0 publisherChildTapeAlignment : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  appendTransitions (canonicalWhole publishingReadySource actual)
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherChildLeafRoster firstLife secondLife life)) =
  appendTransitions (appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual)
    (rootFivePublicationTape firstLife))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life))
publisherChildTapeAlignment actual firstLife secondLife life =
  trans
    (sym (appendTransitionsAssociative (canonicalWhole publishingReadySource actual)
      (rootFivePublicationTape firstLife)
      (appendTransitions
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife))
        (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)))))
    (sym (appendTransitionsAssociative (appendTransitions (canonicalWhole publishingReadySource actual)
      (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life))))
