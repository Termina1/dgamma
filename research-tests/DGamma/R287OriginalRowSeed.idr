module DGamma.R287OriginalRowSeed

import Data.List.Elem
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R236ReselectionGeometry
import DGamma.R266EmbedOccurrence
import DGamma.R278ExactOccurrenceSplit
import DGamma.R264ControlRow
import DGamma.R279BodyOrchestrationAt
import DGamma.R279CoreOrchestrationCell
import DGamma.R279BundleOrchestrationCell
import DGamma.R285OriginalRoleHit
import DGamma.R287RoleControlAt

%default total
%unbound_implicits off

||| Seed the lookup from the checked row of the exact native role. The
||| dependent split is observed at the stored core/attachment member;
||| both literal lifts in R285 then read the lookup at that original cut.
public export
0 r287OriginalRowSeed :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, controlled : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} -> (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  {action : Action name key value world error} -> {expected : Parent name} -> {control : O19LocalControl controlled action} ->
  {row : R264ControlRow nameEq keyEq expected controlled control leftCell} ->
  R287RoleControlAt (orchestrationOrigin role) expected control row ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled
    (registry (actionBeforeState (r285OriginalRoleHit role))) = Just (controlFiber row)
r287OriginalRowSeed {name} {key} {world} {error} {value} {nameEq} {keyEq} {leftOwner} {controlled} {first} {sourceLast}
    {l0} {l1} {source} {leftBlock} {leftCell}
    (MkR279BodyOrchestrationAt end core attached same coreGrammar attachedGrammar _)
    (R287CoreControlAt kind member sourceRow) = observe (r278ExactOccurrenceSplit leftCell core member) Refl
  where
    0 sourceRole : R279BodyOrchestrationAt leftBlock leftCell
    sourceRole = MkR279BodyOrchestrationAt end core attached same coreGrammar attachedGrammar
      (Left (member, R279CoreChildControl controlled kind sourceRow))

    0 observe : (seen : (earlier : Transitions (blockStart leftBlock) l0 ** later : Transitions l1 end **
        appendTransitions earlier (MoreTransitions leftCell later) = core)) ->
      (0 exact : r278ExactOccurrenceSplit leftCell core member = seen) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled
        (registry (actionBeforeState (r285OriginalRoleHit sourceRole))) = Just (controlFiber sourceRow)
    observe (_ ** _ ** _) exact = rewrite exact in controlLookup sourceRow
r287OriginalRowSeed {name} {key} {world} {error} {value} {nameEq} {keyEq} {leftOwner} {controlled} {first} {sourceLast}
    {l0} {l1} {source} {leftBlock} {leftCell}
    (MkR279BodyOrchestrationAt end core attached same coreGrammar attachedGrammar _)
    (R287AttachedControlAt kind member prior earlier sourceRow) = observe (r278ExactOccurrenceSplit leftCell attached member) Refl
  where
    0 sourceRole : R279BodyOrchestrationAt leftBlock leftCell
    sourceRole = MkR279BodyOrchestrationAt end core attached same coreGrammar attachedGrammar
      (Right (member, R279BundleRootControl prior controlled kind earlier sourceRow))

    0 observe : (seen : (front : Transitions end l0 ** later : Transitions l1 (blockEnd leftBlock) **
        appendTransitions front (MoreTransitions leftCell later) = attached)) ->
      (0 exact : r278ExactOccurrenceSplit leftCell attached member = seen) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled
        (registry (actionBeforeState (r285OriginalRoleHit sourceRole))) = Just (controlFiber sourceRow)
    observe (_ ** _ ** _) exact = rewrite exact in controlLookup sourceRow
