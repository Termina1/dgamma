module DGamma.R267ControlRootParents

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.R246ControlBirthReadback
import DGamma.R267MappedCell
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Link the independently observed origin row to the source grammar's
||| row at the very same physical cut. Transfer only immutable parentage.
public export
0 r267ControlRootParents : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, sourceEnd, targetEnd, start, end : SystemState name key value world error} ->
  {source : Transitions initial sourceEnd} -> {target : Transitions initial targetEnd} -> {segment : Transitions start end} ->
  {chain : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq source target} ->
  {at : Nat} -> {action : Action name key value world error} -> {local : LocatedActionOccurrence action segment} ->
  (root : name) -> (mapped : R267MappedCell chain at local) ->
  (native : Fiber name key value world error) -> lookupFiber @{nameEq} root (registry (actionBeforeState local)) = Just native ->
  fiberParent native = Root ->
  (rows : R246ControlBirthReadback name key world error value nameEq (finiteDerivationOccurrenceCorrespondence chain)
    root (mappedHit mapped)) ->
  (controlOldRow rows = native, fiberParent (controlOldRow rows) = Root, fiberParent (controlNewRow rows) = Root)
r267ControlRootParents {nameEq} root mapped native found parent rows =
  certify (justInjective (trans (sym (controlOldFound rows))
    (replace {p = \state => lookupFiber @{nameEq} root (registry state) = Just native} (sym (mappedSourceCut mapped)) found)))
  where
    0 certify : controlOldRow rows = native ->
      (controlOldRow rows = native, fiberParent (controlOldRow rows) = Root, fiberParent (controlNewRow rows) = Root)
    certify same = (same, trans (cong fiberParent same) parent,
      trans (sym (cong Builtin.fst (controlImmutable rows))) (trans (cong fiberParent same) parent))
