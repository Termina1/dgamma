module DGamma.R253ReturnedChildExclusions

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253BodyOccurrence
import DGamma.R253ChildExclusion
import DGamma.R253ReturnedActionClass
import DGamma.R253TripleActionClass

%default total
%unbound_implicits off

||| Whichever actual window is selected, neither Root1 nor Root4 is
||| generated in its body. The real Child3 generation is not excluded.
public export
0 r253ReturnedChildExclusions :
  {initial, final : SystemState Nat R45Key R45Value Unit String} -> {tape : Transitions initial final} ->
  ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape tape ->
  {actor : Nat} ->
  (block : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor tape) ->
  (NoGeneratedChild 1 (blockBody block), NoGeneratedChild 4 (blockBody block))
r253ReturnedChildExclusions origins block =
  (r253ChildExclusion 1 (blockBody block)
    (\parent, payload, hit => fst (r253ReturnedActionClass origins (OInsert 1 (ChildOf parent) payload)
      (r253BodyOccurrence block hit)) Refl),
   r253ChildExclusion 4 (blockBody block)
    (\parent, payload, hit => snd (r253ReturnedActionClass origins (OInsert 4 (ChildOf parent) payload)
      (r253BodyOccurrence block hit)) Refl))
