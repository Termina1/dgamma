module DGamma.L2R73GuardFromNativeRelease

import Builtin
import Prelude.Types
import Prelude.Basics
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R3Attached
import DGamma.L2R6ForcedScan
import DGamma.L2R32NativeBarriers
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual source child row and shared declaration of an AttachedRelease
||| imply the concrete native guard at that Remove. Neither a bounded scan
||| nor an ATTACH occurrence appears in the implication.
export
0 guardFromNativeRelease : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (actor : name) -> (comp : Component key value world error) ->
  (release : DGamma.L2R3Attached.AttachedRelease name key world error value ne actor run comp) ->
  ownChildReleaseStep ne ke comp (actionBeforeState (releaseOccurrence release)) (ORemove (releasedChild release)) = True
guardFromNativeRelease ne ke actor comp release =
  rewrite releaseFound release in rewrite releaseParent release in
    sharedKeyOverlaps ke (componentProvisions (fiberComponent (releasedFiber release)))
      (componentProvisions comp) (sharedProvision release) (childDeclares release) (rootDeclares release)
