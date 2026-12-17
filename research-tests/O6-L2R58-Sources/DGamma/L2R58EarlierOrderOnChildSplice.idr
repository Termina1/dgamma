module DGamma.L2R58EarlierOrderOnChildSplice

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R33LeafBlocks
import DGamma.L2R35LeafSuffix
import DGamma.L2R39ExtendedWindow
import DGamma.L2R44CanonicalRun
import DGamma.L2R48BoundWindows
import DGamma.L2R53NativePublisher
import DGamma.L2R53ReadySource
import DGamma.L2R54PublicationTape
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56PublisherWindows
import DGamma.L2R57ChildLife
import DGamma.L2R58ReturnedPublisherOrder
import DGamma.L2R58ChildForeignLifecycle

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

%default total
%unbound_implicits off

||| Keep the real earlier 5-to-4 order and its stored between-segment on
||| the exact Child3 splice. Only final supported activity is supplied;
||| no later life for either publisher follows from the actual Child3 pair.
export
0 earlierOrderOnChildSplice : (actual : CanonicalReleaseReturn publishingReadySource) ->
  (firstLife : PublishedRootLife 5 False (canonicalDestination publishingReadySource actual)) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (windows : AdjacentPublisherWindows (canonicalWhole publishingReadySource actual) firstLife secondLife) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  (0 activeFive : supportedActiveAt @{fst fixtureDictionaries} 5 (childReached life) = True) ->
  (0 activeFour : supportedActiveAt @{fst fixtureDictionaries} 4 (childReached life) = True) ->
  (order : BlockBefore Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions (appendTransitions (appendTransitions (canonicalWhole publishingReadySource actual)
      (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)))
    5 4
    (extendLocatedWindow (placedWindow (fiveWindow windows))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)) Refl
      (fst (childPairHasNoPublisherLife life)) activeFive)
    (extendLocatedWindow (placedWindow (fourWindow windows))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)) Refl
      (snd (childPairHasNoPublisherLife life)) activeFour) **
    betweenBlocks order = betweenBlocks (fiveBeforeFour windows))
earlierOrderOnChildSplice actual firstLife secondLife windows life activeFive activeFour =
  returnedPublisherOrderAfterSuffix actual firstLife secondLife windows
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life))
    (fst (childPairHasNoPublisherLife life)) (snd (childPairHasNoPublisherLife life))
    activeFive activeFour
