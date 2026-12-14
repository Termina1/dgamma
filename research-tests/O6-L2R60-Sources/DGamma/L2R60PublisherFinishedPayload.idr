module DGamma.L2R60PublisherFinishedPayload

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R24SingletonFinish
import DGamma.L2R53Publisher
import DGamma.L2R60PublisherOpenedPayload

%default total
%unbound_implicits off

||| The singleton-finish payload with its real stored undo. That undo
||| captures the restriction of the fresh table, not a guessed empty map.
public export
publisherFinishedCell : Bool -> Fiber Nat Bool (\_ => Unit) Unit String
publisherFinishedCell key = finishPayloadAfterEffect (snd fixtureDictionaries)
  (publisherOpenedCell key) id EmptyView (MkLocalState () (publisherTable key))
  (\(MkLocalState later _) => MkLocalState later
    (restrictOwnedPreservingOrder @{snd fixtureDictionaries} (componentProvisions (fiberComponent (publisherOpenedCell key)))
      (ownedValues (fiberTable (publisherOpenedCell key)))))
