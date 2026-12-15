module DGamma.R262ReachedRestriction

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R262OpenedCore
import DGamma.R262RestrictedObstruction
import DGamma.R262TargetCut
import Decidable.Equality

%default total
%unbound_implicits off

||| On the run's actual reached tape, retain the checked core and root
||| even if the exact-cut restricted block is refused by its exterior.
public export
record R262ReachedRestriction
  {name, key, world, error : Type} {value : key -> Type}
  {protocol : RegistrationProtocol key value world error} {nameEq : DecEq name} {keyEq : DecEq key}
  {initial, final : SystemState name key value world error} {source : Transitions initial final}
  {root : name} {component : Component key value world error} {origin, position, fuel : Nat}
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position}
  {word : List (Action name key value world error, RuleTag)} {run : R259RootRun fuel packet}
  (owner : name) (interval : R261TargetInterval word run) where
  constructor MkR262ReachedRestriction
  reachedCut : R262TargetCut (cursorTrace (rootCursor (targetRootCursor interval))) position word root component
  reachedOpening : R262OpenedCore nameEq keyEq owner (targetCore reachedCut)
  0 reachedInstalled : InstalledTrace name key world error value nameEq keyEq owner (actualBody reachedOpening)
  0 reachedRootChecked : checkedApplyAction @{nameEq} @{keyEq} (OInsert root Root component) (rightCut reachedCut) =
    Just (OInsertTag, rootEnd reachedCut)
  0 reachedRestriction :
    Either (R262RestrictedObstruction nameEq owner (targetBefore reachedCut)
        (MoreTransitions (targetRootEdge reachedCut) (targetAfterRoot reachedCut)))
      (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner
          (cursorTrace (rootCursor (targetRootCursor interval))) **
        ((the (DPair (SystemState name key value world error) (Transitions initial))
            (blockPreStart block ** traceBeforeBlock block) = (leftCut reachedCut ** targetBefore reachedCut)),
         (the (DPair (SystemState name key value world error)
             (\state => Transitions state (cursorFinal (rootCursor (targetRootCursor interval)))))
            (blockEnd block ** traceAfterBlock block) =
            (rightCut reachedCut ** MoreTransitions (targetRootEdge reachedCut) (targetAfterRoot reachedCut)))))
