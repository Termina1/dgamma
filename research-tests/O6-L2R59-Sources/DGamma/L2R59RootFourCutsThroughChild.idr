module DGamma.L2R59RootFourCutsThroughChild

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R33LeafBlocks

import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R39ExtendedWindow

import DGamma.L2R48BoundWindows
import DGamma.L2R53NativePublisher
import DGamma.L2R54PublicationTape
import DGamma.L2R56PublisherSingleton
import DGamma.L2R56PublisherWindows
import DGamma.L2R57ChildLife
import DGamma.L2R58ChildForeignLifecycle
import DGamma.L2R58ExtendWindowCuts
import DGamma.L2R59FinalPublisherActivity

%default total
%unbound_implicits off

||| Root4's own start and through windows read their old native cuts
||| on the prolonged tape. Final activity is derived from the exact cells
||| and checked Child3 life, not supplied to this consumer.
export
0 actualRootFourCutsThroughChild : {0 cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (past : Transitions (siblingState 0) cut) ->
  (firstLife : PublishedRootLife 5 False cut) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (old : AdjacentPublisherWindows past firstLife secondLife) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  WindowAtNativeCuts 4
    (appendTransitions (appendTransitions (appendTransitions past (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)))
    (appendTransitions past (rootFivePublicationTape firstLife))
    (appendTransitions (appendTransitions past (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
actualRootFourCutsThroughChild past firstLife secondLife old life =
  extendWindowAtNativeCuts (fourWindow old) (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life))
    (snd (childPairHasNoPublisherLife life)) (snd (actualFinalPublisherActivity firstLife secondLife life))
