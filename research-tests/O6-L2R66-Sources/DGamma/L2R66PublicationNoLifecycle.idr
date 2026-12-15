module DGamma.L2R66PublicationNoLifecycle

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher
import DGamma.L2R54PublicationTape

%default total
%unbound_implicits off

||| Only Root5 acts in this checked publication life.
export
0 publicationNoLifecycle : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : PublishedRootLife 5 False start) -> (other : Nat) -> (0 apart : Not (the Nat 5 = other)) ->
  NoLifecycleBy other (rootFivePublicationTape life)
publicationNoLifecycle life other apart =
  NoLifecycleByStep (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5) LBeginTag (pubBegan life)) _ (\_ => apart)
    (NoLifecycleByStep (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5) LFinishTag (pubFinished life))
      NoTransitions (\_ => apart) NoLifecycleByEnd)
