module DGamma.L2R92EmptyChildRightOverlap

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData

%default total
%unbound_implicits off

||| Child5's actual component declares no provision keys. This direction
||| of overlap tests every key of the moving Root against the empty list.
export
0 emptyChildRightOverlap : (provision : CoeffectSpec Bool) ->
  provisionOverlap @{snd fixtureDictionaries} provision (componentProvisions (smallComponent False)) = False
emptyChildRightOverlap provision = scan (dependencies provision)
  where
    0 scan : (keys : List Bool) -> any (\k => elemDec @{snd fixtureDictionaries} k []) keys = False
    scan [] = Refl
    scan (_ :: rest) = scan rest
