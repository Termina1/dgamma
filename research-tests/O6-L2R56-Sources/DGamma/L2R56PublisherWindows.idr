module DGamma.L2R56PublisherWindows

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R35LeafSuffix
import DGamma.L2R48BoundWindows
import DGamma.L2R53NativePublisher
import DGamma.L2R54PublicationTape
import DGamma.L2R56PublisherSingleton

%default total
%unbound_implicits off

||| Two located CP3 windows on the very same two-publisher splice, with
||| physical readbacks of both cuts and the actual order between windows.
public export
record AdjacentPublisherWindows
  {0 initial, start : SystemState Nat Bool (\_ => Unit) Unit String}
  (0 past : Transitions initial start)
  (0 firstLife : PublishedRootLife 5 False start)
  (0 secondLife : PublishedRootLife 4 True (pubEnd firstLife)) where
  constructor MkAdjacentPublisherWindows
  0 fiveWindow : WindowAtNativeCuts 5
    (appendTransitions (appendTransitions past (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
    past (appendTransitions past (rootFivePublicationTape firstLife))
  0 fourWindow : WindowAtNativeCuts 4
    (appendTransitions (appendTransitions past (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
    (appendTransitions past (rootFivePublicationTape firstLife))
    (appendTransitions (appendTransitions past (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
  0 fiveBeforeFour : BlockBefore Nat Bool Unit String (\_ => Unit)
    (fst fixtureDictionaries) (snd fixtureDictionaries)
    (appendTransitions (appendTransitions past (rootFivePublicationTape firstLife))
      (leafLifeTrace (fst fixtureDictionaries) (snd fixtureDictionaries) (publisherSingleton 4 secondLife)))
    5 4 (placedWindow fiveWindow) (placedWindow fourWindow)
