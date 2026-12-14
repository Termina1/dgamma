module DGamma.L2R60PublisherStageRead

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher

%default total
%unbound_implicits off

||| An actual reachable iterator with the exact no-provider publisher
||| descriptor on the named tape. The readback holds at every effect origin.
public export
record PublisherStageRead {first, last : SystemState Nat Bool (\_ => Unit) Unit String}
    (trace : Transitions first last) (actor : Nat) (key : Bool) where
  constructor MkPublisherStageRead
  publisherStage : IteratorStage Nat Bool Unit String (\_ => Unit) actor trace
  0 publisherStageReads : (origin : EffectState Nat Bool (\_ => Unit) Unit) ->
    iteratorStageOutcome publisherStage origin =
      iteratorStageOutcomeComponentData (fst fixtureDictionaries) (snd fixtureDictionaries)
        actor (publishingRoot key) EmptyView (publishingStep key) [] origin
