module DGamma.R257TriplePlannedOutputExact

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R251ReadJust
import DGamma.R252OrderRoute
import DGamma.R252PlanOrderRoute
import DGamma.R252RouteOutput
import DGamma.R252RouteRefusal
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TriplePlanned
import DGamma.R252TripleReplay
import DGamma.R252TripleRoute
import DGamma.R252TripleTape
import DGamma.R252TripleUnique
import DGamma.R256InterpretSemanticRoute
import DGamma.R257PlanSemanticRoute
import DGamma.R257PlannedEligibility
import DGamma.R256TripleObservations
import DGamma.R256TripleObservedPositive
import DGamma.R257TriplePlannedRouteExact
import DGamma.R257TriplePlannedSelected
import Data.Maybe

%default total
%unbound_implicits off

||| Both observations are of the very same interpreter call. Injectivity
||| of Right, not an asserted tape equality, identifies the two payloads.
public export
0 r257TriplePlannedOutputExact : fst (snd (fst r257TriplePlannedSelected)) = observedOutput (fst r256TripleObservedPositive)
r257TriplePlannedOutputExact = rightOnly (trans (sym plannedRight) (snd r256TripleObservedPositive))
  where
    0 rightOnly : {failure, reached : Type} -> {x, y : reached} -> the (Either failure reached) (Right x) = Right y -> x = y
    rightOnly Refl = Refl

    0 plannedRight : r256InterpretSemanticRoute r45Protocol r45NameEq r45KeyEq r252TripleRoute r252TripleTape
      r252TripleBlocks r252TripleReplay r252TripleUnique = Right (fst (snd (fst r257TriplePlannedSelected)))
    plannedRight = replace {p = \route => r256InterpretSemanticRoute r45Protocol r45NameEq r45KeyEq route r252TripleTape
      r252TripleBlocks r252TripleReplay r252TripleUnique = Right (fst (snd (fst r257TriplePlannedSelected)))}
      r257TriplePlannedRouteExact (snd (snd (snd (fst r257TriplePlannedSelected))))
