module DGamma.L2R59ActualPublisherOrder

import Data.DPair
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
import DGamma.L2R58ExtendPhysicalOrder
import DGamma.L2R59FinalPublisherActivity

%default total
%unbound_implicits off

||| Lift the existing publisher order onto the actual longer tape and
||| retain its exact gap. Both final activities now follow from the checked
||| lives, not from assumptions about the target cut. No Child3 ordering.
export
0 actualPublisherOrderThroughChild : {0 cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (past : Transitions (siblingState 0) cut) ->
  (firstLife : PublishedRootLife 5 False cut) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (old : AdjacentPublisherWindows past firstLife secondLife) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  (order : BlockBefore Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions (appendTransitions (appendTransitions past (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)))
    5 4
    (extendLocatedWindow (placedWindow (fiveWindow old))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)) Refl
      (fst (childPairHasNoPublisherLife life)) (fst (actualFinalPublisherActivity firstLife secondLife life)))
    (extendLocatedWindow (placedWindow (fourWindow old))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life)) Refl
      (snd (childPairHasNoPublisherLife life)) (snd (actualFinalPublisherActivity firstLife secondLife life))) **
    betweenBlocks order = betweenBlocks (fiveBeforeFour old))
actualPublisherOrderThroughChild past firstLife secondLife old life =
  extendPhysicalOrder (placedWindow (fiveWindow old)) (placedWindow (fourWindow old)) (fiveBeforeFour old)
    (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childPair life))
    (fst (childPairHasNoPublisherLife life)) (snd (childPairHasNoPublisherLife life))
    (fst (actualFinalPublisherActivity firstLife secondLife life)) (snd (actualFinalPublisherActivity firstLife secondLife life))
