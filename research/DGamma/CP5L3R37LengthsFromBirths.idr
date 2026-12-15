module DGamma.CP5L3R37LengthsFromBirths

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R32BirthLengthAt
import DGamma.CP5L3R32BirthLengthDemand
import DGamma.CP5L3R32FixedBirthLengths
import DGamma.CP5L3R37BilateralBirths
import DGamma.CP5L3R37ExactBirthDemand
import DGamma.CP5L3R37ExactBirthPair
import DGamma.CP5L3R37LengthFromExactPair
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 l3r37LengthsFromBirths :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {firstL, endL, firstR, endR : SystemState name key value world error} ->
  {tapeL : Transitions firstL endL} -> {tapeR : Transitions firstR endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  L3R37BilateralBirths inputs -> L3R32FixedBirthLengths inputs
l3r37LengthsFromBirths exact = MkL3R32FixedBirthLengths
  (\child, stamp, current, cell, found, parent, generated, ordinary =>
    l3r37LengthFromExactPair (birthsToRight exact child stamp current cell found parent generated ordinary))
  (\child, stamp, current, cell, found, parent, generated, ordinary =>
    l3r37LengthFromExactPair (birthsToLeft exact child stamp current cell found parent generated ordinary))
