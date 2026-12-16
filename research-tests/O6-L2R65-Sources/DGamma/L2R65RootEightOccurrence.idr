module DGamma.L2R65RootEightOccurrence

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R53Publisher
import DGamma.L2R65RootEightTape

%default total
%unbound_implicits off

||| Locate the real last birth after any supplied typed history, without
||| comparing the registries or equating proof-carrying transitions.
public export
0 rootEightOccurrence : {first, start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (past : Transitions first start) ->
  (born : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    start (OInsert 8 Root (publishingRoot True)) OInsertTag) ->
  LocatedActionOccurrence (OInsert 8 Root (publishingRoot True)) (appendTransitions past (rootEightTape born))
rootEightOccurrence {start} past born = MkLocatedActionOccurrence start (earlyApplicationFinal born) past
  (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (OInsert 8 Root (publishingRoot True)) OInsertTag
    (earlyApplicationChecked born)) NoTransitions Refl Refl
