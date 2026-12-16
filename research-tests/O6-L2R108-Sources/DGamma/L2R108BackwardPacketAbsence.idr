module DGamma.L2R108BackwardPacketAbsence

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.L2R108NativeDecisions
import DGamma.L2R108EmptyPayload
import DGamma.L2R108OriginalCheckedCells
import DGamma.L2R108ForeignLookupObserved

%default total
%unbound_implicits off

||| Backwards along the five actual checked operations under a foreign
||| observer. All these equality transports are erased.
export
0 backwardPacketAbsence : {name, key, world, error : Type} -> {value : key -> Type} ->
  (obs : DecEq name) -> {owner, child, root : name} ->
  {0 a, z : SystemState name key value world error} -> {0 core : Transitions a z} ->
  (0 cells : OriginalCheckedCells owner child core) -> (0 notOwner : Not (root = owner)) -> (0 notChild : Not (root = child)) ->
  (0 late : lookupFiber @{obs} {name} {key} {world} {error} {value} root (registry z) = Nothing) ->
  lookupFiber @{obs} {name} {key} {world} {error} {value} root (registry a) = Nothing
backwardPacketAbsence obs {owner} {child} {root}
    (FiveChecked a b c d e z ins begin finish retire remove comp _ _ insertRan beginRan finishRan retireRan removeRan)
    notOwner notChild late =
  trans (sym (foreignLookupObserved (fst (nativeDecisions ins)) obs (snd (nativeDecisions ins)) root
    (OInsert child (ChildOf owner) comp) OInsertTag a b notChild insertRan))
  (trans (sym (foreignLookupObserved (fst (nativeDecisions begin)) obs (snd (nativeDecisions begin)) root
    (LBegin owner) LBeginTag b c notOwner beginRan))
    (trans (sym (foreignLookupObserved (fst (nativeDecisions finish)) obs (snd (nativeDecisions finish)) root
      (LAdvance owner) LFinishTag c d notOwner finishRan))
      (trans (sym (foreignLookupObserved (fst (nativeDecisions retire)) obs (snd (nativeDecisions retire)) root
        (ORetire child) ORetireTag d e notChild retireRan))
        (trans (sym (foreignLookupObserved (fst (nativeDecisions remove)) obs (snd (nativeDecisions remove)) root
          (ORemove child) ORemoveTag e z notChild removeRan)) late))))
