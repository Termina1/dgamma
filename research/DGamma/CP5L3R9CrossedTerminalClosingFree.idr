module DGamma.CP5L3R9CrossedTerminalClosingFree

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R9CrossedProjectedReplay
import DGamma.CP5L3R9CrossedReplayWord
import DGamma.CP5L3R9CrossedTerminalNoBegin
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Both terminal projections inhabit the exact no-closed-episode predicate;
||| any alleged located episode would observe an L-Begin at its real opening.
export
0 l3r9CrossedTerminalClosingFree : (order : Bool) ->
  NoClosingEpisodes Nat Void Unit Void (const Unit) (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (DPair.snd (l3r9CrossedProjectedReplay True order)))
l3r9CrossedTerminalClosingFree order actor episode =
  l3r9CrossedTerminalNoBegin order actor (transitionCount (traceBeforeOpening episode))
    (trans (cong (rawClosingActionAt Nat Void Unit Void (const Unit) (transitionCount (traceBeforeOpening episode)))
      (sym (locatedDecomposition episode)))
      (rawClosingActionAtSplit Nat Void Unit Void (const Unit) (traceBeforeOpening episode)
        (beginTransition (closedOpening (locatedEpisode episode)))
        (appendTransitions (closedTransitions (locatedEpisode episode)) (traceAfterClosing episode))))
