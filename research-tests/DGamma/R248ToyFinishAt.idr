module DGamma.R248ToyFinishAt

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP4DeletionGenerationScan
import DGamma.R220BATrajectory
import DGamma.R240SealedHead
import DGamma.R248ToyAtReadback
import DGamma.R248NativeAdvanceCurrent
import Data.Fin
import Decidable.Equality

%default total
%unbound_implicits off

||| Locate a real Finish (not just an LAdvance word), retaining public
||| native readback and the independent generation scans on both cuts.
public export
0 r248ToyFinishAt :
  {initial, end : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (tape : Transitions initial end) -> (slot : Fin (transitionCount tape)) -> (actor : Nat) ->
  r220ProjectedEdge tape slot = (LAdvance actor, LFinishTag) ->
  (hit : LocatedActionOccurrence (LAdvance actor) tape **
    (locatedActionOrdinal hit = finToNat slot, r240TagAt (finToNat slot) tape = Just LFinishTag,
     scanFinalLive (scanGenerations (the (DecEq Nat) %search) Z [] (appendTransitions (beforeActionOccurrence hit)
       (MoreTransitions (locatedTransition hit) NoTransitions))) =
     scanFinalLive (scanGenerations (the (DecEq Nat) %search) Z [] (beforeActionOccurrence hit))))
r248ToyFinishAt tape slot actor observed = case r248ToyAtReadback tape slot (LAdvance actor) LFinishTag observed of
  (hit ** (coordinate, _, tag)) => (hit ** (coordinate, tag, r248NativeAdvanceCurrent (the (DecEq Nat) %search) hit))
