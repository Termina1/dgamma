module DGamma.L2R65ChildReleaseLead

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R65OwnerArrival
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished
import DGamma.L2R65ChildRelease
import DGamma.L2R65ReleasedEpisode

%default total
%unbound_implicits off

||| The physical three-edge core leading to the new child Remove.
public export
0 childReleaseLead : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {provider : Fiber Nat Bool (\_ => Unit) Unit String} -> (episode : ReleasedEpisode start provider) ->
  Transitions (earlyApplicationFinal (opening episode))
    (MkSystemState (releaseWorld (released episode)) (releaseCells (released episode)))
childReleaseLead episode =
  MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries)
    (OInsert 7 (ChildOf 6) (anchorComponent True)) OInsertTag (childInserted (birth episode)))
    (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (LAdvance 6) LFinishTag
      (ownerFinished (finish episode)))
      (MoreTransitions (Fired (fst fixtureDictionaries) (snd fixtureDictionaries) (ORetire 7) ORetireTag
        (childRetired (released episode))) NoTransitions))
