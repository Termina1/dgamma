module DGamma.CP5L3R52OpenedAligned

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Split the real last opening out of its own aligned original. Preservation
||| discharges validity immediately after Begin, not at a nominated cut.
public export
0 l3r52OpenedAligned :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> {actor : name} ->
  {first, last : SystemState name key value world error} -> {tape : Transitions first last} ->
  (opening : LastOpeningResult name key world error value nameEq keyEq actor tape) ->
  AlignedTransitions name key world error value nameEq keyEq tape ->
  registryWellFormed @{nameEq} @{keyEq} first = True ->
  ( AlignedTransitions name key world error value nameEq keyEq (traceAfterLastOpening opening),
    registryWellFormed @{nameEq} @{keyEq} (openingStart opening) = True )
l3r52OpenedAligned {name} {key} {world} {error} {value} nameEq keyEq {actor} {first} {last}
    (MkLastOpeningResult pre opened prior (MkBeginStep checked) following split _) aligned valid =
  case alignedAppendSplit prior (MoreTransitions (Fired nameEq keyEq (LBegin actor) LBeginTag checked) following)
    (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
    (priorAligned, AlignedStep _ _ _ _ tailAligned) =>
      (tailAligned, preservationTheoremProof nameEq keyEq (LBegin actor) pre opened LBeginTag
        (alignedTraceWellFormedEnd nameEq keyEq prior priorAligned valid)
        (checkedActionProjects nameEq keyEq (LBegin actor) pre opened LBeginTag checked))
