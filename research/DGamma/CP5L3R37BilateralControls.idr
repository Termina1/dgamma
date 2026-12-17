module DGamma.CP5L3R37BilateralControls

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R37StampedControl
import Decidable.Equality

%default total
%unbound_implicits off

||| At every actual stamped non-root control, each direction supplies some
||| actual control of the same kind at the historical image. No relationship
||| between the two selectors, positions, ordering, or multiplicities.
public export
record L3R37BilateralControls
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name)
  {0 initial, leftFinal, rightFinal : SystemState name key value world error}
  (0 leftTrace : Transitions initial leftFinal)
  (0 rightTrace : Transitions initial rightFinal)
  (history : RegistrationGenerationBijection name) where
  constructor MkL3R37BilateralControls
  0 controlToRight : (source : L3R37StampedControl nameEq leftTrace) ->
    (target : L3R37StampedControl nameEq rightTrace **
      (controlRemoval target = controlRemoval source,
       generationForward history (controlCurrent source) = controlCurrent target))
  0 controlToLeft : (source : L3R37StampedControl nameEq rightTrace) ->
    (target : L3R37StampedControl nameEq leftTrace **
      (controlRemoval target = controlRemoval source,
       generationBackward history (controlCurrent source) = controlCurrent target))
