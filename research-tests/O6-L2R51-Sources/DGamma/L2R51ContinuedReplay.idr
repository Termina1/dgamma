module DGamma.L2R51ContinuedReplay

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R36SiblingCells
import DGamma.L2R38Root4Frame
import DGamma.L2R38Root45Cells
import DGamma.L2R50SiblingContinuation
import DGamma.L2R51LeafLifeReplay

%default total
%unbound_implicits off

||| Extend any valid base correspondence using six separately checked
||| native lives. Obtain the actual cells before each Begin from its
||| own branch, and follow the actor's actual loading/Finish edges.
export
0 siblingLivesOccurrenceReplay : (base : SiblingRouteBasis) ->
  (left : SiblingLives (originalBoundary base)) -> (right : SiblingLives (returnedBoundary base)) ->
  RelationalReplayCorrespondence Nat Bool Unit String (\key => Unit)
    (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base)))
    (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) ->
  RelationalReplayCorrespondence Nat Bool Unit String (\key => Unit)
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))) left)
    (extendSiblingBase (appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))) right)
siblingLivesOccurrenceReplay base left right past = case observeSiblingLives left (originalBoundaryCells base) of
  (childL, rootL, _) => case observeSiblingLives right (returnedBoundaryCells base) of
    (childR, rootR, _) => r97AppendRelationalReplayCorrespondence
      (appendTransitions (appendTransitions prefixL childTapeL) fourTapeL) fiveTapeL
      (appendTransitions (appendTransitions prefixR childTapeR) fourTapeR) fiveTapeR
      (r97AppendRelationalReplayCorrespondence (appendTransitions prefixL childTapeL) fourTapeL
        (appendTransitions prefixR childTapeR) fourTapeR
        (r97AppendRelationalReplayCorrespondence prefixL childTapeL prefixR childTapeR past childReplay)
        (singletonLeafLifeReplay (fst fixtureDictionaries) (snd fixtureDictionaries) 4 Root
          (componentProvisions (anchorComponent True)) (fourLife left) (fourLife right)
          (otherFinishedCell childL 4 notChild) (otherFinishedCell childR 4 notChild)))
      (singletonLeafLifeReplay (fst fixtureDictionaries) (snd fixtureDictionaries) 5 Root
         (componentProvisions (anchorComponent False)) (fiveLife left) (fiveLife right)
         (snd (root5AcrossRoot4 rootL)) (snd (root5AcrossRoot4 rootR)))
  where
    0 notChild : Not (the Nat 4 = 3)
    notChild Refl impossible
    0 prefixL : Transitions (siblingState 0) (originalBoundary base)
    prefixL = appendTransitions siblingPrefix (releaseRouteTrace (originalRelease base))
    0 prefixR : Transitions (siblingState 0) (returnedBoundary base)
    prefixR = appendTransitions siblingPrefix (releaseRouteTrace (returnedRelease base))
    0 childTapeL : Transitions (originalBoundary base) (afterChild left)
    childTapeL = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife left)
    0 childTapeR : Transitions (returnedBoundary base) (afterChild right)
    childTapeR = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (childLife right)
    0 fourTapeL : Transitions (afterChild left) (afterFour left)
    fourTapeL = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife left)
    0 fourTapeR : Transitions (afterChild right) (afterFour right)
    fourTapeR = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fourLife right)
    0 fiveTapeL : Transitions (afterFour left) (afterFive left)
    fiveTapeL = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fiveLife left)
    0 fiveTapeR : Transitions (afterFour right) (afterFive right)
    fiveTapeR = leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (fiveLife right)
    0 childReplay : RelationalReplayCorrespondence Nat Bool Unit String (\key => Unit) childTapeL childTapeR
    childReplay = singletonLeafLifeReplay (fst fixtureDictionaries) (snd fixtureDictionaries) 3 (ChildOf 0)
      (MkCoeffectSpec [] UniqueNil) (childLife left) (childLife right) (originalBoundaryCells base 3) (returnedBoundaryCells base 3)
