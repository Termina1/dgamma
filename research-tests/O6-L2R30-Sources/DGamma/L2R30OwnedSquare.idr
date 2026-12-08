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
