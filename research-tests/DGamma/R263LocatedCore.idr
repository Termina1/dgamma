module DGamma.R263LocatedCore

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261AdvancePrefix
import DGamma.R261TargetInterval
import DGamma.R262OpenedCore
import DGamma.R262TargetCut
import DGamma.R263SourceBodyCut
import DGamma.R263SplitSourceBody
import Decidable.Equality

%default total
%unbound_implicits off

||| Keep the original body's exact unconsumed residue alongside the
||| checked target cut and the transported earlier-lifecycle exclusion.
public export
record R263LocatedCore
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {source : Transitions initial final}
  {root : name} {component : Component key value world error} {origin, position, fuel : Nat}
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position}
  {run : R259RootRun fuel packet} {owner : name} {word : List (Action name key value world error, RuleTag)}
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet)))
  (interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run) where
  constructor MkR263LocatedCore
  0 sourceContact : transitionCount (traceBeforeBlock block) = S position
  0 sourceLeading : R261AdvancePrefix owner (blockBody block) word
  sourceCut : R263SourceBodyCut (blockBody block) word
  0 sourceFromPrefix : sourceCut = r263SplitSourceBody sourceLeading
  reachedCut : R262TargetCut (cursorTrace (rootCursor (targetRootCursor interval))) position ((LBegin owner, LBeginTag) :: word) root component
  reachedOpening : R262OpenedCore nameEq keyEq owner (targetCore reachedCut)
  0 reachedRootChecked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) (rightCut reachedCut) =
    Just (OInsertTag, rootEnd reachedCut)
  0 reachedPrefixClear : NoLifecycleBy owner (targetBefore reachedCut)
