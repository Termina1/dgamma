module DGamma.L2R51FiniteTerminal

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike

%default total
%unbound_implicits off

||| Any derivation with a real node gives a full bundle at its terminal
||| tape. The Done case only identifies the entire dependent tape, not
||| just the endpoint. Use the existing sealed result's exported accessor.
export
0 finiteTerminalBundleOrIdentity : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 protocol : RegistrationProtocol key value world error} -> {0 ne : DecEq name} -> {0 ke : DecEq key} ->
  {0 initial, sourceEnd, targetEnd : SystemState name key value world error} ->
  {0 source : Transitions initial sourceEnd} -> {0 target : Transitions initial targetEnd} ->
  FiniteAdjacentSwapDerivation name key world error value protocol ne ke source target ->
  Either
    (the (cut : SystemState name key value world error ** Transitions initial cut) (sourceEnd ** source) = (targetEnd ** target))
    (ReplayInvariantBundle name key world error value protocol ne ke target)
finiteTerminalBundleOrIdentity {name} {key} {world} {error} {value} {protocol} {ne} {ke} {initial}
    FiniteAdjacentSwapDone = Left Refl
finiteTerminalBundleOrIdentity {name} {key} {world} {error} {value} {protocol} {ne} {ke} {initial}
    (FiniteAdjacentSwapStep _ _ _ _ _ _ _ result _ tail) = Right (follows (swappedPremises result) tail)
  where
    0 follows : {0 mid, end : SystemState name key value world error} ->
      {0 current : Transitions initial mid} -> {0 last : Transitions initial end} ->
      ReplayInvariantBundle name key world error value protocol ne ke current ->
      FiniteAdjacentSwapDerivation name key world error value protocol ne ke current last ->
      ReplayInvariantBundle name key world error value protocol ne ke last
    follows bundle FiniteAdjacentSwapDone = bundle
    follows _ (FiniteAdjacentSwapStep _ _ _ _ _ _ _ result _ next) = follows (swappedPremises result) next
