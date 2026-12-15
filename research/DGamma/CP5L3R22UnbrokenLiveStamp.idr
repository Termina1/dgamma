module DGamma.CP5L3R22UnbrokenLiveStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4DeletionInactiveInvariant
import DGamma.CP5L3R22ParentBoundary
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a same-owner insertion or removal can change a generation lookup.
||| A boundary-free action therefore cannot modify the stamped parent row.
public export
0 l3r22UnbrokenLiveStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (site : Nat) -> (parent : name) ->
  (action : Action name key value world error) -> (live : GenerationEnvironment name) ->
  Not (L3R22ParentBoundary parent action) ->
  lookupCurrentGeneration @{nameEq} parent (advanceGenerationEnvironment @{nameEq} site action live) =
    lookupCurrentGeneration @{nameEq} parent live
l3r22UnbrokenLiveStamp nameEq site parent action@(OInsert actor role component) live clear =
  lookupAdvanceGenerationOther nameEq site action parent
    (\same => clear (replace {p = \n => L3R22ParentBoundary n action} (sym same) L3R22BoundaryInsert)) live
l3r22UnbrokenLiveStamp nameEq site parent (ORetire _) live clear = Refl
l3r22UnbrokenLiveStamp nameEq site parent action@(ORemove actor) live clear =
  lookupAdvanceGenerationOther nameEq site action parent
    (\same => clear (replace {p = \n => L3R22ParentBoundary n action} (sym same) L3R22BoundaryRemove)) live
l3r22UnbrokenLiveStamp nameEq site parent (LBegin _) live clear = Refl
l3r22UnbrokenLiveStamp nameEq site parent (LAdvance _) live clear = Refl
l3r22UnbrokenLiveStamp nameEq site parent (LDivert _) live clear = Refl
l3r22UnbrokenLiveStamp nameEq site parent (LLeave _) live clear = Refl
l3r22UnbrokenLiveStamp nameEq site parent (LUnload _) live clear = Refl
