module DGamma.R252TripleTails

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R251FinishEpisode
import DGamma.R251SerialEpisode
import DGamma.R252TripleCut
import DGamma.R252TripleEpisodes

%default total
%unbound_implicits off

||| Suffixes at the three genuine opening cursors; all come from one
||| serial chain of the checked source episodes.
public export
0 r252TripleTails :
  (Transitions (r252TripleCut 1) (r252TripleCut 7),
   Transitions (r252TripleCut 3) (r252TripleCut 7),
   Transitions (r252TripleCut 5) (r252TripleCut 7))
r252TripleTails = (attach (fst r252TripleEpisodes) middle, middle, last)
  where
    0 attach : {actor : Nat} -> {cursor : SystemState Nat R45Key R45Value Unit String} ->
      (episode : R251SerialEpisode Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor cursor) ->
      Transitions (episodeEndState episode) (r252TripleCut 7) -> Transitions cursor (r252TripleCut 7)
    attach episode suffix = MoreTransitions (beginTransition (episodeBegin episode))
      (appendTransitions (episodeBody episode) suffix)

    0 last : Transitions (r252TripleCut 5) (r252TripleCut 7)
    last = attach (snd (snd r252TripleEpisodes)) NoTransitions

    0 middle : Transitions (r252TripleCut 3) (r252TripleCut 7)
    middle = attach (fst (snd r252TripleEpisodes)) last
