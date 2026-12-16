module DGamma.L2R93EmptyDeclarationNoOverlap

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Use the actual declaration's empty key list, not equality to a fixed component.
export
0 emptyDeclarationNoOverlap : {key : Type} -> (ke : DecEq key) -> (moving, resident : CoeffectSpec key) ->
  (0 empty : dependencies resident = []) -> provisionOverlap @{ke} moving resident = False
emptyDeclarationNoOverlap {key} ke moving resident empty =
  trans (cong (\keys => any (\k => elemDec @{ke} k keys) (dependencies moving)) empty) (scan (dependencies moving))
  where
    0 scan : (keys : List key) -> any (\k => elemDec @{ke} k []) keys = False
    scan [] = Refl
    scan (_ :: rest) = scan rest
