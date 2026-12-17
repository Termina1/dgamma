module DGamma.L2R30OwnedSquare

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.CP4DeletionCommuteCore
import DGamma.L2R5Extensional
import DGamma.L2R10PhaseScan
import DGamma.L2R29ChildSquare
import DGamma.L2R30LeafFrames
import Decidable.Equality

%default total
%unbound_implicits off

||| Unlike an existential alternative edge pair, this companion retains its
||| exact checked equations at known operation-built cuts under ne and ke.
public export
record SiblingChecks (name, key, world, error : Type) (value : key -> Type)
  (ne : DecEq name) (ke : DecEq key) (ambient : world) (source : Registry name key value world error)
  (a, b : name) where
  constructor MkSiblingChecks
  0 checkedEarlyB : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (ORemove b) (MkSystemState ambient source) = Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} b source))
  0 checkedLateA : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (ORemove a) (MkSystemState ambient (deleteBinding @{ne} b source)) =
    Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} a (deleteBinding @{ne} b source)))

||| Source-local construction: lift the actual late B check back; preserve
||| A's source binding across B; get validity for the second check from the
||| *new* first check. This is the equation-retaining counterpart of R29 C7.
public export
0 siblingChecks : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (ambient : world) -> (source : Registry name key value world error) ->
  (owner, a, b : name) -> (0 apart : Not (b = a)) ->
  ReadyLeaf name key world error value ne owner a source -> ReadyLeaf name key world error value ne owner b source ->
  (0 valid : registryWellFormed {name} {key} {world} {error} {value} @{ne} @{ke} (MkSystemState ambient source) = True) ->
  (0 oldB : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
    (ORemove b) (MkSystemState ambient (deleteBinding @{ne} a source)) =
    Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} b (deleteBinding @{ne} a source)))) ->
  SiblingChecks name key world error value ne ke ambient source a b
siblingChecks {name} {key} {world} {error} {value} ne ke ambient source owner a b apart aReady bReady valid oldB =
  MkSiblingChecks early
    (checkReadyLeaf ne ke owner a ambient (deleteBinding @{ne} b source)
      (readyLeafAfterDelete ne owner a b source (\eq => apart (sym eq)) aReady)
      (checkedActionTargetValid ne ke (ORemove b) (MkSystemState ambient source)
        (MkSystemState ambient (deleteBinding @{ne} b source)) ORemoveTag early))
  where
    0 early : checkedApplyAction {name} {key} {world} {error} {value} @{ne} @{ke}
      (ORemove b) (MkSystemState ambient source) = Just (ORemoveTag, MkSystemState ambient (deleteBinding @{ne} b source))
    early = removeBackAcrossDelete ne ke b a ambient source apart (leafChildless bReady) valid oldB

||| Read the true source parent of a checked leaf; any declaration is
||| carried in the same source binding, not reconstructed from a label.
export
0 readyOwner : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ambient : world) -> (source : Registry name key value world error) ->
  (owner, child : name) -> ReadyLeaf name key world error value ne owner child source ->
  phaseActionOwner {name} {key} {world} {error} {value} ne (MkSystemState ambient source) (ORemove child) = Just owner
readyOwner ne ambient source owner child (MkReadyLeaf fiber found parent retired inactive empty) =
  rewrite found in rewrite parent in Refl
