module DGamma.CP5L3R22SurvivingMatch

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ParentOpening
import DGamma.CP5L3R22RetainedCut
import Decidable.Equality

%default total
%unbound_implicits off

||| One actual match at two original retained cuts. The matcher identifies
||| corresponding parent generations and activation-local positions, not
||| equality of the two physical openings or of their prior episode ranks.
public export
record L3R22SurvivingMatch
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name) (mapping : RegistrationGenerationBijection name)
  {firstL, finalL, firstR, finalR : SystemState name key value world error}
  (left : Transitions firstL finalL) (right : Transitions firstR finalR)
  (eventL, eventR : RegistrationEvent name key world error value) where
  constructor MkL3R22SurvivingMatch
  cutL : L3R22RetainedCut nameEq left eventL
  cutR : L3R22RetainedCut nameEq right eventR
  0 retainedMatch : RegistrationEventMatch mapping eventL eventR
  0 markerL : L3R22ParentOpening nameEq (eventParent eventL) (leftMatchedActivation retainedMatch)
    left (MoreTransitions (birthEdge cutL) (postBirthTape cutL)) (birthIndex cutL)
  0 markerR : L3R22ParentOpening nameEq (eventParent eventR) (rightMatchedActivation retainedMatch)
    right (MoreTransitions (birthEdge cutR) (postBirthTape cutR)) (birthIndex cutR)
