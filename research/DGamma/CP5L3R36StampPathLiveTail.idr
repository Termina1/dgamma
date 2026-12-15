module DGamma.CP5L3R36StampPathLiveTail

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R17LiveTail
import DGamma.CP5L3R26StampResidencePath
import Decidable.Equality

%default total
%unbound_implicits off

||| Project the exact registry cells from a same-stamp path. Carry the
||| source read separately so each tail constructor uses its next cut's read.
public export
0 l3r36StampPathLiveTail :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {child : name} -> {stamp : RegistrationGeneration name} ->
  {first, end : SystemState name key value world error} -> {tape : Transitions first end} ->
  {site, last : Nat} -> {live, finalLive : GenerationEnvironment name} ->
  {0 scanned : GenerationTraceScan nameEq site live tape last finalLive} ->
  L3R26StampResidencePath child stamp scanned ->
  (cell : Fiber name key value world error **
    (lookupFiber @{nameEq} child (registry first) = Just cell, L3R17LiveTail nameEq child tape))
l3r36StampPathLiveTail (L3R26ResidentEnd cell _ found) = (cell ** (found, L3R17LiveEnd))
l3r36StampPathLiveTail (L3R26ResidentStep edge rest cell _ found later) =
  case l3r36StampPathLiveTail later of
    (next ** (nextFound, presentLater)) => (cell ** (found, L3R17LiveStep edge rest next nextFound presentLater))
