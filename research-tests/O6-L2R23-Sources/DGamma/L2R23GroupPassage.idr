module DGamma.L2R23GroupPassage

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
import DGamma.CP5ConfluenceDeletionChainSpike
import DGamma.L2R5Extensional
import DGamma.L2R6Iteration
import DGamma.L2R6ForcedScan
import DGamma.L2R10PhaseScan
import DGamma.L2R18NativePassage
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R23TailReplay
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The crossed retire is internal because its actual native source looks
||| up a child of the owner; a raw action tag alone does not establish this.
export
0 retireNonExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {root, owner : name} ->
  {source, end : SystemState name key value world error} ->
  (step : ForeignRetire name key world error value ne ke root owner source end) ->
  RootOrchestrationStep ne (foreignRetireEdge step) -> Void
retireNonExternal {ne} {owner} {source} step external =
  case trans (sym (rootInputHasNoPhaseOwner ne (foreignRetireEdge step) external))
    (rewrite retireFound step in cong phaseParentOwner (retireParent step)) of
    Refl impossible
