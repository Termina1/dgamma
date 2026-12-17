module DGamma.L2R58ReturnedPublisherBegins

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R34Native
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
import DGamma.L2R39ParentStem
import DGamma.L2R42Normalize
import DGamma.L2R44SourceChoice
import DGamma.L2R45Source
import DGamma.L2R53Publisher
import DGamma.L2R56PublisherWindows

%default total
%unbound_implicits off

||| Physically locate both checked publisher Begins on the actual long
||| tape. The older base and real Root5 trace give the two exact prefixes.
export
0 locateReturnedPublisherBegins : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  (LocatedActionOccurrence (LBegin 5)
    (appendTransitions (canonicalWhole publishingReadySource actual)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster firstLife secondLife life))),
   LocatedActionOccurrence (LBegin 4)
    (appendTransitions (canonicalWhole publishingReadySource actual)
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
        (publisherChildLeafRoster firstLife secondLife life))))
locateReturnedPublisherBegins actual firstLife secondLife life =
    (MkLocatedActionOccurrence (canonicalDestination publishingReadySource actual) (pubOpened firstLife)
      (canonicalWhole publishingReadySource actual)
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5) LBeginTag (pubBegan firstLife))
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5) LFinishTag
        (pubFinished firstLife)) fourAndChild) Refl Refl,
     MkLocatedActionOccurrence (pubEnd firstLife) (pubOpened secondLife)
      (appendTransitions (canonicalWhole publishingReadySource actual) (rootFivePublicationTape firstLife))
      (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 4) LBeginTag (pubBegan secondLife))
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 4) LFinishTag
        (pubFinished secondLife)) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)))
      Refl (appendTransitionsAssociative (canonicalWhole publishingReadySource actual)
        (rootFivePublicationTape firstLife) fourAndChild))
  where
    0 fourAndChild : Transitions (pubEnd firstLife) (childReached life)
    fourAndChild = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries)
      (LeafLifeThen 4 (pubBegan secondLife) (pubFinished secondLife) (childPair life))
