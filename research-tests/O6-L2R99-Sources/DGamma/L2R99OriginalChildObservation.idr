module DGamma.L2R99OriginalChildObservation

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdgeDictionaries

%default total
%unbound_implicits off

||| Observation on exactly one original checked transition. The child is
||| runtime data taken from its action, not reconstructed from the proof.
public export
record OriginalChildObservation {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String}
    (0 edge : Transition a b) where
  constructor SawOriginalChild
  observedChild : Component Bool (\_ => Unit) Unit String
  0 originalChildAction : transitionAction edge = OInsert 5 (ChildOf 2) observedChild
  0 originalChildTag : transitionTag edge = OInsertTag
  0 originalChildPayload : EmptyChildPayload observedChild
  0 originalChildChecked : checkedApplyAction @{fst (packetEdgeDictionaries edge)}
    @{snd (packetEdgeDictionaries edge)} (OInsert 5 (ChildOf 2) observedChild) a = Just (OInsertTag, b)
