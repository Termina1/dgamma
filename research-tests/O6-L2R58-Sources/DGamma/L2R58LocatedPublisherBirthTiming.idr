module DGamma.L2R58LocatedPublisherBirthTiming

import Data.DPair
import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R44CanonicalRun
import DGamma.L2R53NativePublisher
import DGamma.L2R53ReadySource
import DGamma.L2R56PublisherWindows
import DGamma.L2R57ChildLife
import DGamma.L2R58PublisherBirthBeforeOwnLife
import DGamma.L2R58PublisherChildRoster
import DGamma.L2R58PublisherBirthBeforeTail
import DGamma.L2R58PublisherBaseNoLife
import DGamma.L2R58ReturnedPublisherBirths
import DGamma.L2R58ReturnedPublisherBegins

import DGamma.L2R35LeafSuffix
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
import DGamma.L2R54PublicationTape
import DGamma.L2R56PublisherSingleton

%default total
%unbound_implicits off

||| Root5's actual routed birth precedes its actual checked Begin.
||| Both occurrences are read from the same indexed roster tape; the
||| earlier R56 windows give the genuine base-history observation.
export
0 locatedRootFiveBirthTiming :
  (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  (older : AdjacentPublisherWindows (canonicalWhole publishingReadySource actual) firstLife secondLife) ->
  LT (locatedActionOrdinal (fst (locateReturnedPublisherBirths actual firstLife secondLife life)))
     (locatedActionOrdinal (fst (locateReturnedPublisherBegins actual firstLife secondLife life)))
locatedRootFiveBirthTiming actual firstLife secondLife life older =
  publisherBirthBeforeOwnLifeAtCut (canonicalWhole publishingReadySource actual)
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
      (publisherChildLeafRoster firstLife secondLife life))
    (fst (publisherBaseNoLife older))
    (fst (locateReturnedPublisherBirths actual firstLife secondLife life))
    (publisherBirthBeforeTail actual firstLife secondLife life
      (fst (locateReturnedPublisherBirths actual firstLife secondLife life)))
    (fst (locateReturnedPublisherBegins actual firstLife secondLife life)) Refl Refl
