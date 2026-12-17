module DGamma.R248ToyAtReadback

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R220BATrajectory
import DGamma.R221PhysicalOccurrence
import DGamma.R240SealedHead
import DGamma.R248LocatedTagReadback
import Data.Fin

%default total
%unbound_implicits off

||| Produce a typed occurrence from the fast finite payload read, preserve
||| the native coordinate, and authenticate the public tag lookup without
||| reducing that lookup at any concrete tape.
public export
0 r248ToyAtReadback :
  {initial, end : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  (tape : Transitions initial end) -> (slot : Fin (transitionCount tape)) ->
  (action : Action Nat ToyKey ToyValue ToyRuntime String) -> (tag : RuleTag) ->
  r220ProjectedEdge tape slot = (action, tag) ->
  (hit : LocatedActionOccurrence action tape **
    (locatedActionOrdinal hit = finToNat slot, transitionTag (locatedTransition hit) = tag,
     r240TagAt (finToNat slot) tape = Just tag))
r248ToyAtReadback tape slot wanted tag exact = case r220LocatePayload tape slot of
  (observed ** original ** (position, read)) =>
    case r221RelabelLocation tape original (trans (cong fst read) (cong fst exact)) of
      (hit ** (coordinate, sameTag)) =>
        (hit ** (trans coordinate position, trans sameTag (trans (cong snd read) (cong snd exact)),
          r248LocatedTagReadback tape hit (trans coordinate position) (trans sameTag (trans (cong snd read) (cong snd exact)))))
