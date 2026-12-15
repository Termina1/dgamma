module DGamma.R272RemainingFinishRejectsBlock

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R266CrossedWidth
import DGamma.R266OccursOffset
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R268CollectResidue
import DGamma.R268NativeCut
import DGamma.R268TerminalOwner
import DGamma.R272CoreFinish
import DGamma.R272NoBlockAcrossPending
import DGamma.R272ReadRemainingFinish
import DGamma.R272StopGeometry
import DGamma.R272TerminalOpeningSites

%default total
%unbound_implicits off

||| The completed opening Finish is already left of the pending root.
||| A genuinely remaining Finish is a different physical occurrence on
||| the right. The owner span across these cuts cannot be a full block.
public export
0 r272RemainingFinishRejectsBlock : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, at : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  {core : Transitions start bound} -> (walk : R266ResidualPrefix old owner core (transitionCount core)) ->
  R272StopGeometry {sourceAt} walk -> R272CoreFinish owner (cutBack (originalOwnerSplit (r268CollectResidue walk))) ->
  Not (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner
    (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk)))))
r272RemainingFinishRejectsBlock {owner} {root} {component} {at} {sourceAt} walk geometry finish =
  reject (stopOpeningSites geometry) (r272ReadRemainingFinish (r266ResidualEnd walk) (r268CollectResidue walk) finish)
  where
    0 reject : R272TerminalOpeningSites owner root component sourceAt at (residualEndAt (r266ResidualEnd walk))
      (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk)))) ->
      R239MeasuredSite (LAdvance owner) LFinishTag
        (S (residualEndAt (r266ResidualEnd walk)) + r266OccursOffset (finishOccurrence finish))
        (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk)))) ->
      Not (LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner
        (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk)))))
    reject opening later = r272NoBlockAcrossPending (actualOccurrence (reachedBegin opening))
      (actualOccurrence (reachedPending opening)) (actualOccurrence later)
      (ordered (actualOrdinal (reachedBegin opening)) (actualOrdinal (reachedPending opening))
        (transitive (beginBeforeOpeningFinish opening)
          (lteSuccLeft (replace {p = \index => LTE index (residualEndAt (r266ResidualEnd walk))}
            (sym (finishJustBeforeOriginalPending opening)) (openedPendingLeTerminal opening)))))
      (ordered (actualOrdinal (reachedPending opening)) (actualOrdinal later) (lteAddRight (S (residualEndAt (r266ResidualEnd walk)))))
      where
        0 ordered : {a, b, x, y : Nat} -> a = x -> b = y -> LT x y -> LT a b
        ordered Refl Refl order = order
