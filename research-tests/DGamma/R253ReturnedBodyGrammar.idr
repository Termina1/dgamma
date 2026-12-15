module DGamma.R253ReturnedBodyGrammar

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R224LegacySyntax
import DGamma.R227EmptyRootSyntax
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253BodyOccurrence
import DGamma.R253InspectKeylessGrammar
import DGamma.R253ReturnedActionClass
import DGamma.R253TripleActionClass

%default total
%unbound_implicits off

||| Inspect each reached block individually, using its own body and real
||| origin map to rule out controls. This does not predict the wrapper.
public export
0 r253ReturnedBodyGrammar :
  {initial, final : SystemState Nat R45Key R45Value Unit String} -> {tape : Transitions initial final} ->
  ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape tape ->
  {actor : Nat} ->
  (block : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor tape) ->
  (LegacyActorOnly actor (blockBody block), Either (legacyBodySyntax (blockActorOnly block) = True)
    (legacyBodySyntax (blockActorOnly block) = False, legacyEmptyWrapperSyntax (blockActorOnly block) = True))
r253ReturnedBodyGrammar origins block = r253InspectKeylessGrammar (blockActorOnly block)
  (\child, hit => r253ReturnedActionClass origins (ORetire child) (r253BodyOccurrence block hit))
  (\child, hit => r253ReturnedActionClass origins (ORemove child) (r253BodyOccurrence block hit))
