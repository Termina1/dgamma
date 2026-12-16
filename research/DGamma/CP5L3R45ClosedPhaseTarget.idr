module DGamma.CP5L3R45ClosedPhaseTarget

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R45ClosedLife
import Data.Maybe

%default total
%unbound_implicits off

||| On a classified quiet/nonfailed row, phase is precisely target presence.
||| No provider-name or accumulator information is involved in this bit.
public export
0 l3r45ClosedPhaseTarget :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {deps : List key} -> {provision : CoeffectSpec key} ->
  {life : Lifecycle key value world error name deps provision} -> {target : Maybe (View name deps)} ->
  L3R45ClosedLife life target -> isActive life = isJust target
l3r45ClosedPhaseTarget QuietClean = Refl
l3r45ClosedPhaseTarget (QuietActive _ _) = Refl
