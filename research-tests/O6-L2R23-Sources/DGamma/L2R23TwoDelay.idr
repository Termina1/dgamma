module DGamma.L2R23TwoDelay

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.L2R5Extensional
import DGamma.L2R5ExtensionalRetire
import DGamma.L2R6ForcedScan
import DGamma.L2R6Iteration
import DGamma.L2R8NativeWords
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R20RetireProgress
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R23TailReplay
import DGamma.L2R23GroupPassage
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Re-index a real (possibly just replayed) child Retire for the next root
||| in the same group. Only the name disjointness indices change.
export
0 retireForLaterRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {beforeRoot, afterRoot, owner : name} ->
  {source, end : SystemState name key value world error} ->
  (step : ForeignRetire name key world error value ne ke beforeRoot owner source end) ->
  (0 foreign : Not (owner = afterRoot)) -> (0 other : Not (retiredChild step = afterRoot)) ->
  ForeignRetire name key world error value ne ke afterRoot owner source end
retireForLaterRoot (MkForeignRetire child payload found parent oldForeign oldOther valid checked) foreign other =
  MkForeignRetire child payload found parent foreign other valid checked
