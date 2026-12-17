module DGamma.R272ReadStopGeometry

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R268AfterMeasured
import DGamma.R268CollectResidue
import DGamma.R268EdgeWord
import DGamma.R268NativeCut
import DGamma.R268ReadOwner
import DGamma.R268ReadWord
import DGamma.R268TerminalOwner
import DGamma.R269WalkAdmission
import DGamma.R272CoreFinish
import DGamma.R272NativeRemainderCount
import DGamma.R272ReadStoppedHead
import DGamma.R272ReadTerminalOpening
import DGamma.R272RemainingRequest
import DGamma.R272ScanCoreFinish
import DGamma.R272StopGeometry

%default total
%unbound_implicits off

||| Stop at the actual first refusal and read its surviving core once.
||| The decision concerns an owner Finish in that residue, not an
||| arbitrary later occurrence elsewhere in the source or target.
public export
0 r272ReadStopGeometry : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  R263LocatedCore block interval -> {core : Transitions start bound} ->
  (walk : R266ResidualPrefix (targetRootCursor interval) owner core (transitionCount core)) -> R269WalkAdmission walk ->
  {untried : Nat} -> (0 positive : r272RemainingRequest walk = S untried) -> R272StopGeometry {sourceAt} walk
r272ReadStopGeometry {nameEq} {owner} interval located walk admitted positive =
  MkR272StopGeometry (r272ReadTerminalOpening interval located walk admitted) (r272ReadStoppedHead walk positive)
    (replace {p = LT Z} (sym (trans (r272NativeRemainderCount walk Refl) positive)) (LTESucc LTEZero))
    (r272ScanCoreFinish nameEq owner (cutBack (originalOwnerSplit (r268CollectResidue walk))))
