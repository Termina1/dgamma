module DGamma.R255TripleOriginsLegacy

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OriginalBlockClassSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R253ReturnedBodyGrammar
import Data.List.Elem

%default total
%unbound_implicits off

||| Every selected body on a tape with real R252 origins is semantically
||| legacy, including bodies represented by an empty forced-root wrapper.
||| No statement about the old syntactic checker follows from this family.
public export
0 r255TripleOriginsLegacy :
  {initial, final : SystemState Nat R45Key R45Value Unit String} ->
  {tape : Transitions initial final} -> {order : List Nat} ->
  ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape tape ->
  (blocks : ActorBlockDecomposition Nat R45Key Unit String R45Value r45NameEq r45KeyEq order tape) ->
  (actor : Nat) -> (member : Elem actor order) ->
  LegacyActorOnly actor (blockBody (decomposedBlock blocks actor member))
r255TripleOriginsLegacy origins blocks actor member =
  fst (r253ReturnedBodyGrammar origins (decomposedBlock blocks actor member))
