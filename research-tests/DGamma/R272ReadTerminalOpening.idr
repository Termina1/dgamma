module DGamma.R272ReadTerminalOpening

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R258RootCursor
import DGamma.R259PhysicalWord
import DGamma.R259RootRun
import DGamma.R261AdvancePrefix
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R269ResidualSweep
import DGamma.R269Sweep
import DGamma.R269SweepOrder
import DGamma.R269WalkAdmission
import DGamma.R272ReadPhysicalFinish
import DGamma.R272StablePrefixSite
import DGamma.R272TerminalOpeningSites

%default total
%unbound_implicits off

||| The Begin and first Finish of the actual checked opening are already
||| on the left of the pending root. Keep those exact slots through the
||| admitted residual sweep, including a sweep ending in WidthStop.
public export
0 r272ReadTerminalOpening : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, fuel, width : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  R263LocatedCore block interval -> {core : Transitions start bound} ->
  (walk : R266ResidualPrefix (targetRootCursor interval) owner core width) -> R269WalkAdmission walk ->
  R272TerminalOpeningSites owner root component sourceAt (targetRootOrdinal interval) (residualEndAt (r266ResidualEnd walk))
    (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))
r272ReadTerminalOpening {owner} {root} {component} {sourceAt} {word} interval located walk admitted =
  read (targetActivation interval) (r269ResidualSweep walk admitted)
  where
    0 read : R259PhysicalWord (cursorTrace (rootCursor (targetRootCursor interval))) sourceAt ((LBegin owner, LBeginTag) :: word) ->
      R269Sweep (targetRootOrdinal interval) (residualEndAt (r266ResidualEnd walk)) (residualHistory (r266ResidualEnd walk)) ->
      R272TerminalOpeningSites owner root component sourceAt (targetRootOrdinal interval) (residualEndAt (r266ResidualEnd walk))
        (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))
    read (R259PhysicalCons opening steps) swept = case r272ReadPhysicalFinish (sourceLeading located) steps of
      (slot ** (afterBegin, endAt, finish)) => close slot (trans endAt (trans (plusSuccRightSucc sourceAt (length word))
        (sym (targetWidth interval)))) opening afterBegin finish swept
      where
        0 close : (finishAt : Nat) -> S finishAt = targetRootOrdinal interval ->
          R239MeasuredSite (LBegin owner) LBeginTag sourceAt (cursorTrace (rootCursor (targetRootCursor interval))) ->
          LTE (S sourceAt) finishAt ->
          R239MeasuredSite (LAdvance owner) LFinishTag finishAt (cursorTrace (rootCursor (targetRootCursor interval))) ->
          R269Sweep (targetRootOrdinal interval) (residualEndAt (r266ResidualEnd walk)) (residualHistory (r266ResidualEnd walk)) ->
          R272TerminalOpeningSites owner root component sourceAt (targetRootOrdinal interval) (residualEndAt (r266ResidualEnd walk))
            (cursorTrace (rootCursor (terminalRoot (r266ResidualEnd walk))))
        close finishAt finishes beg lower fin sweep =
          MkR272TerminalOpeningSites
            (r272StablePrefixSite sweep (transitive lower (lteSuccLeft (beforePending finishAt finishes))) beg) finishAt
            (r272StablePrefixSite sweep (beforePending finishAt finishes) fin)
            (rootSite (terminalRoot (r266ResidualEnd walk))) lower finishes (r269SweepOrder sweep)
          where
            0 beforePending : (at : Nat) -> S at = targetRootOrdinal interval -> LT at (targetRootOrdinal interval)
            beforePending at exact = replace {p = LT at} exact reflexive
