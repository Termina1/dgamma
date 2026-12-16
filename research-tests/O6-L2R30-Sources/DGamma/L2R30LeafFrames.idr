module DGamma.L2R30LeafFrames

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionBoundaryDeleted
import DGamma.CP4DeletionPlanSuccess
import DGamma.CP4ProgressNoDeadlock
import DGamma.L2R29ChildRemovals
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| A source-only release credential. The precise binding (hence its full
||| declaration and lifecycle) is retained, independently of any next trace.
public export
record ReadyLeaf (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (owner, child : name) (source : Registry name key value world error) where
  constructor MkReadyLeaf
  leafFiber : Fiber name key value world error
  0 leafFound : lookupFiber {name} {key} {world} {error} {value} @{ne} child source = Just leafFiber
  0 leafParent : fiberParent leafFiber = ChildOf owner
  0 leafRetired : retired leafFiber = True
  0 leafInactive : isInactive (fiberLifecycle leafFiber) = True
  0 leafChildless : hasChild {name} {key} {world} {error} {value} @{ne} child source = False

||| Foreign removal preserves the entire sibling binding, and cannot
||| introduce child pointers. No converse of hasChildDeleteFalse is used.
export
0 readyLeafAfterDelete : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (owner, child, removed : name) -> (source : Registry name key value world error) ->
  (0 apart : Not (child = removed)) -> ReadyLeaf name key world error value ne owner child source ->
  ReadyLeaf name key world error value ne owner child (deleteBinding @{ne} removed source)
readyLeafAfterDelete ne owner child removed source apart (MkReadyLeaf fiber found parent retired inactive empty) =
  MkReadyLeaf fiber (trans (lookupDeleteOther @{ne} child removed apart source) found) parent retired inactive
    (hasChildDeleteFalse ne child removed source empty)

||| The original second Remove's observed guard can be pulled back across
||| a preceding distinct deletion if B was already a leaf at the source.
export
0 removeBackAcrossDelete : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (child, foreign : name) -> (ambient : world) ->
  (source : Registry name key value world error) ->
  (0 apart : Not (child = foreign)) ->
  (0 leaf : hasChild {name} {key} {world} {error} {value} @{ne} child source = False) ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  {tag : RuleTag} -> {target : SystemState name key value world error} ->
  (0 original : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove child)
    (MkSystemState ambient (deleteBinding @{ne} foreign source)) = Just (tag, target)) ->
  checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove child) (MkSystemState ambient source) =
    Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} child source))
removeBackAcrossDelete ne ke child foreign ambient source apart leaf valid {tag} {target} original =
  case removeSuccessView ne ke child ambient (deleteBinding @{ne} foreign source) tag target
    (checkedActionProjects ne ke (ORemove child) _ target tag original) of
    MkRemoveSuccessView fiber found guard empty =>
      checkedFromRaw ne ke (ORemove child) _ _ ORemoveTag valid
        (removeAtPresent ne ke child ambient source fiber
          (trans (sym (lookupDeleteOther @{ne} child foreign apart source)) found)
          (removalGuardWithChildlessness fiber _ _ empty leaf guard))

||| A finite, pairwise distinct roster at ONE cut. It contains neither an
||| alternate trace nor new applicability equations.
public export
data LeafRoster : {name, key, world, error : Type} -> {value : key -> Type} ->
  DecEq name -> name -> Registry name key value world error -> List name -> Type where
  LeafRosterEnd : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {owner : name} -> {source : Registry name key value world error} ->
    LeafRoster {name} {key} {world} {error} {value} ne owner source []
  LeafRosterMore : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {owner, child : name} -> {source : Registry name key value world error} -> {rest : List name} ->
    ReadyLeaf name key world error value ne owner child source -> (0 fresh : Not (Elem child rest)) ->
    LeafRoster {name} {key} {world} {error} {value} ne owner source rest -> LeafRoster {name} {key} {world} {error} {value} ne owner source (child :: rest)

||| The complete remaining same-owner roster survives deletion of a name
||| outside it. Both no-child checks and the exact definitions survive.
export
0 rosterAfterDelete : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (owner, removed : name) -> (source : Registry name key value world error) ->
  {names : List name} -> (0 apart : Not (Elem removed names)) -> LeafRoster {name} {key} {world} {error} {value} ne owner source names ->
  LeafRoster {name} {key} {world} {error} {value} ne owner (deleteBinding @{ne} removed source) names
rosterAfterDelete ne owner removed source apart LeafRosterEnd = LeafRosterEnd
rosterAfterDelete ne owner removed source apart (LeafRosterMore {child} {rest = tailNames} leaf fresh rest) =
  LeafRosterMore (readyLeafAfterDelete ne owner child removed source (\eq => apart (replace {p = \n => Elem n (child :: tailNames) } eq Here)) leaf)
    fresh (rosterAfterDelete ne owner removed source (\later => apart (There later)) rest)

||| Native, checked deletion at the observed source. Actual source validity
||| is necessary; the proof of target validity is supplied by Preservation.
export
0 checkReadyLeaf : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) -> (ambient : world) ->
  (source : Registry name key value world error) ->
  ReadyLeaf name key world error value ne owner child source ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke} (ORemove child) (MkSystemState ambient source) =
    Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} child source))
checkReadyLeaf ne ke owner child ambient source (MkReadyLeaf fiber found parent retired inactive empty) valid =
  checkedFromRaw ne ke (ORemove child) _ _ ORemoveTag valid
    (removeAtPresent ne ke child ambient source fiber found (rewrite retired in rewrite inactive in rewrite empty in Refl))
