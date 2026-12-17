module DGamma.L2R58PublisherChildRoster

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R35LeafSuffix
import DGamma.L2R53NativePublisher
import DGamma.L2R57ChildLife

%default total
%unbound_implicits off

||| The complete appended roster consists of the precise checked Root5,
||| Root4 and Child3 pairs; it carries no additional orchestration edge.
public export
0 publisherChildLeafRoster :
  {0 cut : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (firstLife : PublishedRootLife 5 False cut) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (life : ChildThreeLife (pubEnd secondLife)) ->
  EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [5,4,3] cut (childReached life)
publisherChildLeafRoster firstLife secondLife life =
  LeafLifeThen 5 (pubBegan firstLife) (pubFinished firstLife)
    (LeafLifeThen 4 (pubBegan secondLife) (pubFinished secondLife) (childPair life))
