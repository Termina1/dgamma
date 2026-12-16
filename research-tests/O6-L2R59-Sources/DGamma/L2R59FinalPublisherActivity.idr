module DGamma.L2R59FinalPublisherActivity

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R39CellReadback
import DGamma.L2R53NativePublisher
import DGamma.L2R56FiveRetention
import DGamma.L2R57ChildLife
import DGamma.L2R59PublisherActivityThroughChild

%default total
%unbound_implicits off

||| Obtain actual final activity for both publishers on a checked splice.
||| Root5's observed active cell first survives Root4, then the Child3
||| edges preserve the two production support bits. No final premise.
export
0 actualFinalPublisherActivity : {0 cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (firstLife : PublishedRootLife 5 False cut) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  ( supportedActiveAt @{fst fixtureDictionaries} 5 (childReached life) = True
  , supportedActiveAt @{fst fixtureDictionaries} 4 (childReached life) = True )
actualFinalPublisherActivity firstLife secondLife life =
  ( trans (activityThroughChildLife 5 fiveDifferent life)
      (fst (activeInstalledAtFromCell (fst fixtureDictionaries) 5 (pubEnd secondLife)
        (pubCell firstLife) (snd (rootFiveSurvivesFour firstLife secondLife)) (pubActive firstLife)))
  , trans (activityThroughChildLife 4 fourDifferent life)
      (fst (activeInstalledAtFromCell (fst fixtureDictionaries) 4 (pubEnd secondLife)
        (pubCell secondLife) (pubFound secondLife) (pubActive secondLife))) )
  where
    0 fiveDifferent : Not (the Nat 5 = 3)
    fiveDifferent Refl impossible

    0 fourDifferent : Not (the Nat 4 = 3)
    fourDifferent Refl impossible
