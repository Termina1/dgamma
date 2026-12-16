module DGamma.R281MapOriginalNextCells

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R236ReselectionGeometry
import DGamma.R267MapCell
import DGamma.R267MappedCell
import DGamma.R280LeftNextCell
import DGamma.R281ReachedNextCells
import Decidable.Equality

%default total
%unbound_implicits off

||| Lift each indexed original cut into the literal full source and read
||| its physical image along the cursor's actual history. No adjacency is
||| needed in the original or the reached tape to make either readback.
public export
0 r281MapOriginalNextCells :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1, r0, r1 : SystemState name key value world error} ->
  {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {leftCell : Transition l0 l1} -> {rightCell : Transition r0 r1} ->
  {leftMember : OccursIn leftCell (blockBody leftBlock)} ->
  {rightMember : OccursIn rightCell (actorBlockTrace rightBlock)} ->
  (cursor : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (route : R280LeftNextCell leftBlock rightBlock leftCell rightCell leftMember rightMember) ->
  R281ReachedNextCells cursor route
r281MapOriginalNextCells {source} {leftBlock} {rightBlock} {leftCell} {rightCell} cursor route =
  MkR281ReachedNextCells
    (r267MapCell source (prefixToBlockOpening leftBlock) (blockBody leftBlock) (traceAfterBlock leftBlock)
      (r236LocatedNativeSplit leftBlock) (cursorDerivation cursor)
      (MkLocatedActionOccurrence l0 l1 (fst (leftNativeCut route)) leftCell
        (fst (snd (leftNativeCut route))) Refl (snd (snd (leftNativeCut route)))))
    (r267MapCell source (traceBeforeBlock rightBlock) (actorBlockTrace rightBlock) (traceAfterBlock rightBlock)
      (blockDecomposition rightBlock) (cursorDerivation cursor)
      (MkLocatedActionOccurrence r0 r1 (fst (rightNativeCut route)) rightCell
        (fst (snd (rightNativeCut route))) Refl (snd (snd (rightNativeCut route)))))
