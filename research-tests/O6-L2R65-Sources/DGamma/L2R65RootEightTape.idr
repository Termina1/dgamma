module DGamma.L2R65RootEightTape

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher

%default total
%unbound_implicits off

||| Literal native singleton suffix of the successful Root8 check.
public export
0 rootEightTape : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    start (OInsert 8 Root (publishingRoot True)) OInsertTag) -> Transitions start (earlyApplicationFinal born)
rootEightTape born = MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
  (OInsert 8 Root (publishingRoot True)) OInsertTag (earlyApplicationChecked born)) NoTransitions
