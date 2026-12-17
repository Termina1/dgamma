module DGamma.R273ReadNonstraddlingInterval

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R263LocatedCore
import DGamma.R266CrossedWidth
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R268CollectResidue
import DGamma.R268NativeCut
import DGamma.R268TerminalOwner
import DGamma.R269WalkAdmission
import DGamma.R272CoreFinish
import DGamma.R272ReadTerminalOpening
import DGamma.R272ScanCoreFinish
import DGamma.R273PendingInterval
import DGamma.R273ReadTerminalInterval

%default total
%unbound_implicits off

||| Inspect the actual remainder selected by the admitted sweep, then
||| read the nonstraddling arm at the measured Begin and the cursor's
||| own pending site, aligned by that same cursor's replay bundle.
public export
0 r273ReadNonstraddlingInterval : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, sourceAt, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin sourceAt} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) ->
  R263LocatedCore block interval -> {core : Transitions start bound} ->
  (walk : R266ResidualPrefix (targetRootCursor interval) owner core (transitionCount core)) -> R269WalkAdmission walk ->
  Either (R272CoreFinish owner (cutBack (originalOwnerSplit (r268CollectResidue walk))))
    (Not (R272CoreFinish owner (cutBack (originalOwnerSplit (r268CollectResidue walk)))),
     R273PendingInterval nameEq keyEq owner root component sourceAt (residualEndAt (r266ResidualEnd walk))
       (rootSite (terminalRoot (r266ResidualEnd walk))))
r273ReadNonstraddlingInterval {nameEq} {owner} interval located walk admitted =
  case r272ScanCoreFinish nameEq owner (cutBack (originalOwnerSplit (r268CollectResidue walk))) of
    Yes straddles => Left straddles
    No clear => Right (clear, r273ReadTerminalInterval (r272ReadTerminalOpening interval located walk admitted)
      (rootSite (terminalRoot (r266ResidualEnd walk))) (replayAligned (cursorBundle (rootCursor (terminalRoot (r266ResidualEnd walk))))))
