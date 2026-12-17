module DGamma.L2R54PublicationTape

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher

%default total
%unbound_implicits off

||| The literal two edges of the actual Root5 life, not a separately-built
||| expected-state tape. Its original and returned callers certify their concrete splices.
public export
0 rootFivePublicationTape : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (life : PublishedRootLife 5 False start) -> Transitions start (pubEnd life)
rootFivePublicationTape {start} life =
  MoreTransitions (Fired {before = start} {afterState = pubOpened life}
    (fst fixtureDictionaries) (snd fixtureDictionaries) (LBegin 5) LBeginTag (pubBegan life))
    (MoreTransitions (Fired {before = pubOpened life} {afterState = pubEnd life}
      (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 5) LFinishTag (pubFinished life))
      NoTransitions)
