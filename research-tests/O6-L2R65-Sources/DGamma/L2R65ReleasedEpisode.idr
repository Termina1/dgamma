module DGamma.L2R65ReleasedEpisode

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease

%default total
%unbound_implicits off

||| Successful same-cut chain from the live publication to the new child
||| release. Fields deliberately retain native witnesses rather than
||| expected-state equalities or the keyless R63 fixture.
public export
record ReleasedEpisode (start : SystemState Nat Bool (\_ => Unit) Unit String)
  (provider : Fiber Nat Bool (\_ => Unit) Unit String) where
  constructor MkReleasedEpisode
  arrival : OwnerArrival start provider
  opening : CheckedEarlyApplication Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries)
    (ownerBorn arrival) (LBegin 6) LBeginTag
  birth : ChildBirth (earlyApplicationFinal opening)
  finish : OwnerFinished birth
  released : ChildRelease finish
