module DGamma.L2R56PublisherSingleton

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R35LeafSuffix
import DGamma.L2R53NativePublisher

%default total
%unbound_implicits off

||| EmptyLeafLife is the historical name for a native Begin/Finish spine
||| with no intervening transitions. Its constructors do not require an
||| empty component program; the singleton publisher really runs at Finish.
public export
0 publisherSingleton : (actor : Nat) -> {key : Bool} ->
  {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : PublishedRootLife actor key start) ->
  EmptyLeafLife (fst fixtureDictionaries) (snd fixtureDictionaries) [actor] start (pubEnd life)
publisherSingleton actor life = LeafLifeThen actor (pubBegan life) (pubFinished life) LeafLifeDone
