module DGamma.R263ClearTargetAfter

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R259RootRun
import DGamma.R261TargetInterval
import DGamma.R262InspectExterior
import DGamma.R262TargetCut
import DGamma.R263AppendClear
import DGamma.R263ExteriorHitSite
import DGamma.R263LocatedCore
import DGamma.R263ReadTailOrigin
import DGamma.R263RejectResidueOrigin
import DGamma.R263SourceBodyCut
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual next OInsert is not lifecycle. Any hit strictly later pulls
||| back to the source-body residue or original source exterior; both are
||| genuinely clear under the supplied residue check and noLaterLifecycle.
public export
0 r263ClearTargetAfter : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> (nameEq : DecEq name) -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position, fuel : Nat} ->
  {packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position} ->
  {run : R259RootRun fuel packet} -> {word : List (Action name key value world error, RuleTag)} ->
  {block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))} ->
  {interval : R261TargetInterval ((LBegin owner, LBeginTag) :: word) run} ->
  (core : R263LocatedCore block interval) -> NoLifecycleBy owner (sourceResidue (sourceCut core)) ->
  NoLifecycleBy owner (MoreTransitions (targetRootEdge (reachedCut core)) (targetAfterRoot (reachedCut core)))
r263ClearTargetAfter nameEq {owner} {block} core residueClear =
  NoLifecycleByStep (targetRootEdge (reachedCut core)) (targetAfterRoot (reachedCut core))
    (\life, _ => case trans (sym (cong isLifecycleAction (targetRootAction (reachedCut core)))) life of Refl impossible)
    tailClear
  where
    0 tailClear : NoLifecycleBy owner (targetAfterRoot (reachedCut core))
    tailClear = case r262InspectExterior nameEq owner (targetAfterRoot (reachedCut core)) of
      Right clear => clear
      Left hit => case r263ExteriorHitSite hit of
        (at ** request ** tag ** (site, bound, life, owned)) =>
          void (r263RejectResidueOrigin block (sourceCut core)
            (r263AppendClear (traceAfterBlock block) residueClear (noLaterLifecycle block))
            (r263ReadTailOrigin core site) life owned)
