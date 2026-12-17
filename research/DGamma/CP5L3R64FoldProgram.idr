module DGamma.CP5L3R64FoldProgram

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R60Unload
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R61PrefixPlan
import DGamma.CP5L3R64AdvancePartitionProgram
import DGamma.CP5L3R64ClosePartitionProgram
import DGamma.CP5L3R64NeutralFrameProgram
import DGamma.CP5L3R64OffProgram
import DGamma.CP5L3R64ProgramRow
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Complementary induction on the literal physical prefix plan. For one
||| queried name compute its stable subword, with genuine matched program
||| traversal exactly while reloading or Active, not a length invariant.
public export
0 l3r64FoldProgram :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, cut, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {physical : Transitions first cut} ->
  {letters : List (L3R61Forward whole)} -> (actor : name) ->
  (0 empty : bindings (registry first) = []) -> AlignedTransitions name key world error value nameEq keyEq whole ->
  L3R61PrefixPlan nameEq keyEq whole physical letters ->
  (selected : List (L3R61Forward whole) ** complement : List (L3R61Forward whole) **
    (L3R61Partition actor letters selected complement,
     l3r64ProgramRow nameEq keyEq actor selected (lookupFiber @{nameEq} actor (registry cut))))
l3r64FoldProgram {first} {nameEq} {keyEq} actor empty aligned (L3R61PrefixStart _ _ _) =
  ([] ** [] ** (L3R61PartitionNil,
    snd (l3r64OffProgram nameEq keyEq actor first [] (emptyRegistryUninstalled nameEq actor first empty)) Refl))
l3r64FoldProgram {nameEq} {keyEq} actor empty aligned (L3R61PrefixFrame _ _ _ {physical} edge remaining split neutral _ previous) =
  case l3r64FoldProgram actor empty aligned previous of
    (selected ** complement ** (part, program)) => (selected ** complement ** (part,
      l3r64NeutralFrameProgram nameEq keyEq actor physical edge remaining split aligned neutral program))
l3r64FoldProgram {nameEq} {keyEq} actor empty aligned (L3R61PrefixAdvance _ _ _ label sameKey previous) =
  case l3r64FoldProgram actor empty aligned previous of
    (_ ** _ ** (part, program)) => l3r64AdvancePartitionProgram nameEq keyEq actor label sameKey aligned part program
l3r64FoldProgram actor empty aligned (L3R61PrefixClose _ _ _ closing Refl Refl erased _ _ previous) =
  case l3r64FoldProgram actor empty aligned previous of
    (_ ** _ ** (part, program)) => l3r64ClosePartitionProgram closing actor erased part program
