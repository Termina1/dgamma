module DGamma.CP5L3R44PortableBirths

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R43PortableStaticCriterion
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Forget the parent and retirement observations without changing either map
||| or either original birth site. Injectivity identifies the queried stamp.
public export
0 l3r44PortableBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  L3R43PortableStaticDemand inputs -> L3R37BilateralBirths inputs
l3r44PortableBirths demand = MkL3R37BilateralBirths
  (\actor, stamp, current, cell, found, parent, owned, ordinary =>
    case portableFromLeft demand actor stamp current cell found parent owned ordinary of
      MkL3R43PortableStaticCriterion component leftParent rightParent left right currentL currentR _ _ _ _ _ _ =>
        MkL3R37ExactBirthPair component leftParent rightParent left right
          (justInjective (trans (sym current) currentL)) currentR)
  (\actor, stamp, current, cell, found, parent, owned, ordinary =>
    case portableFromRight demand actor stamp current cell found parent owned ordinary of
      MkL3R43PortableStaticCriterion component leftParent rightParent left right currentL currentR _ _ _ _ _ _ =>
        MkL3R37ExactBirthPair component rightParent leftParent right left
          (justInjective (trans (sym current) currentR)) currentL)
