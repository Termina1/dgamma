module DGamma.CP5L3R21NoControlWord

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import Data.List
import Data.List.Quantifiers
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift individually checked empty-control heads to an empty actual
||| control roster, without reducing a whole proof-object tape.
public export
0 l3r21NoControlWord : {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {ops : List (Action Nat Void (const Unit) Unit Void)} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
  (start : Nat) -> (live : GenerationEnvironment Nat) ->
  L3R7CheckedWord nameEq keyEq ops tape ->
  All (\action => (at : Nat) -> (env : GenerationEnvironment Nat) ->
    (source : SystemState Nat Void (const Unit) Unit Void) -> l3r13ControlHead nameEq at env source action = []) ops ->
  l3r13ControlRoster nameEq start live tape = []
l3r21NoControlWord start live L3R7CheckedEnd [] = Refl
l3r21NoControlWord {nameEq} {first} start live
  (L3R7CheckedNext action tag checked _ tail native) (quietHead :: rest) =
    rewrite quietHead start live first in
      l3r21NoControlWord (S start) (advanceGenerationEnvironment @{nameEq} start action live) native rest
