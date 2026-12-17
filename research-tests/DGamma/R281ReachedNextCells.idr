module DGamma.R281ReachedNextCells

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R280LeftNextCell
import Decidable.Equality

%default total
%unbound_implicits off

||| The two pointed cells of the next original request, in the very same
||| reached cursor history. Each image retains a native edge, both cuts,
||| an action and tag readback, and its own distinct source-origin equation.
||| The original reasons live on the route index, not in a reached grammar.
public export
record R281ReachedNextCells
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error}
  {nameEq : DecEq name} {keyEq : DecEq key} {leftOwner, rightOwner : name}
  {first, sourceLast, l0, l1, r0, r1 : SystemState name key value world error}
  {source : Transitions first sourceLast}
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source}
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source}
  {leftCell : Transition l0 l1} {rightCell : Transition r0 r1}
  {leftMember : OccursIn leftCell (blockBody leftBlock)}
  {rightMember : OccursIn rightCell (actorBlockTrace rightBlock)}
  (cursor : O19ReachedCursor name key world error value protocol nameEq keyEq source)
  (route : R280LeftNextCell leftBlock rightBlock leftCell rightCell leftMember rightMember) where
  constructor MkR281ReachedNextCells
  0 reachedLeft : R267MappedCell (cursorDerivation cursor) (transitionCount (prefixToBlockOpening leftBlock))
    (MkLocatedActionOccurrence l0 l1 (fst (leftNativeCut route)) leftCell
      (fst (snd (leftNativeCut route))) Refl (snd (snd (leftNativeCut route))))
  0 reachedRight : R267MappedCell (cursorDerivation cursor) (transitionCount (traceBeforeBlock rightBlock))
    (MkLocatedActionOccurrence r0 r1 (fst (rightNativeCut route)) rightCell
      (fst (snd (rightNativeCut route))) Refl (snd (snd (rightNativeCut route))))
