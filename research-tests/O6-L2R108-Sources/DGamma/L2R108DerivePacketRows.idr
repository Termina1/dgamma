module DGamma.L2R108DerivePacketRows

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R91FixedRegistryLookupDecision
import DGamma.L2R108NativeDecisions
import DGamma.L2R108OriginalCheckedCells
import DGamma.L2R108EmptyPayload
import DGamma.L2R108OwnerChildDistinct
import DGamma.L2R108ForeignLookupObserved
import DGamma.L2R108ChildBornLookup
import DGamma.L2R108ChildRetiredLookup
import DGamma.L2R108BirthBack
import DGamma.L2R108RetireBack
import DGamma.L2R108RemoveBack
import DGamma.L2R108BeginObservations
import DGamma.L2R108FinishObservations
import DGamma.L2R108PacketRows

%default total
%unbound_implicits off

||| Run the erased source/readback proof forward for rows and backward for
||| declarations, without any second native trial at the original states.
export
0 derivePacketRows : {name, key, world, error : Type} -> {value : key -> Type} ->
  (obs : DecEq name) -> (scanKey : DecEq key) -> (moving : Component key value world error) -> {owner, child : name} ->
  {0 a, z : SystemState name key value world error} -> {0 core : Transitions a z} ->
  (0 cells : OriginalCheckedCells owner child core) ->
  (0 allowed : rootDeclaredProvisionsFree name key world error value scanKey moving z = True) ->
  PacketRows obs scanKey moving owner child core
derivePacketRows {name} {key} {world} {error} {value} obs scanKey moving {owner} {child}
    (FiveChecked a b c d e z ins begin finish retire remove comp empty _ insertRan beginRan finishRan retireRan removeRan) allowed =
  case nativeBeginObservations (fst (nativeDecisions begin)) (snd (nativeDecisions begin)) scanKey owner moving b c beginRan of
    (opened ** (atOpen, backBegin)) => case nativeFinishObservations (fst (nativeDecisions finish)) (snd (nativeDecisions finish))
        scanKey owner moving c d opened (trans (fixedRegistryLookupDecision (fst (nativeDecisions finish))
          (fst (nativeDecisions begin)) owner (registry c)) atOpen) finishRan of
      (active ** (atFinish, backFinish)) => consume active atFinish (backFinish permittedD) backBegin
  where
    0 apart : Not (owner = child)
    apart = ownerChildDistinct (fst (nativeDecisions ins)) (snd (nativeDecisions ins)) owner child comp a b insertRan

    0 atBirth : lookupFiber @{obs} {name} {key} {world} {error} {value} child (registry b) = Just (freshFiber comp (ChildOf owner))
    atBirth = checkedChildBirthLookup (fst (nativeDecisions ins)) obs (snd (nativeDecisions ins)) owner child comp a b insertRan

    0 childOnFinish : lookupFiber @{obs} {name} {key} {world} {error} {value} child (registry d) = Just (freshFiber comp (ChildOf owner))
    childOnFinish = trans (foreignLookupObserved (fst (nativeDecisions finish)) obs (snd (nativeDecisions finish)) child
      (LAdvance owner) LFinishTag c d (\same => apart (sym same)) finishRan)
      (trans (foreignLookupObserved (fst (nativeDecisions begin)) obs (snd (nativeDecisions begin)) child
        (LBegin owner) LBeginTag b c (\same => apart (sym same)) beginRan) atBirth)

    0 childAtRetire : lookupFiber @{fst (nativeDecisions retire)} {name} {key} {world} {error} {value}
      child (registry d) = Just (freshFiber comp (ChildOf owner))
    childAtRetire = trans (fixedRegistryLookupDecision (fst (nativeDecisions retire)) obs child (registry d)) childOnFinish

    0 childOnRetire : lookupFiber @{obs} {name} {key} {world} {error} {value} child (registry e) = Just (retireFiber (freshFiber comp (ChildOf owner)))
    childOnRetire = checkedChildRetireLookup (fst (nativeDecisions retire)) obs (snd (nativeDecisions retire)) child
      (freshFiber comp (ChildOf owner)) d e childAtRetire retireRan

    0 permittedE : rootDeclaredProvisionsFree name key world error value scanKey moving e = True
    permittedE = nativeChildRemovePermission (fst (nativeDecisions remove)) (snd (nativeDecisions remove)) scanKey owner child moving comp e z empty
      (trans (fixedRegistryLookupDecision (fst (nativeDecisions remove)) obs child (registry e)) childOnRetire) removeRan allowed

    0 permittedD : rootDeclaredProvisionsFree name key world error value scanKey moving d = True
    permittedD = nativeChildRetirePermission (fst (nativeDecisions retire)) (snd (nativeDecisions retire))
      scanKey owner child moving comp d e childAtRetire retireRan permittedE

    0 consume : (active : Fiber name key value world error) ->
      (0 atFinish : lookupFiber @{fst (nativeDecisions finish)} {name} {key} {world} {error} {value} owner (registry d) = Just active) ->
      (0 permittedC : rootDeclaredProvisionsFree name key world error value scanKey moving c = True) ->
      (0 backBegin : (0 later : rootDeclaredProvisionsFree name key world error value scanKey moving c = True) ->
        rootDeclaredProvisionsFree name key world error value scanKey moving b = True) ->
      PacketRows obs scanKey moving owner child (MoreTransitions ins (MoreTransitions begin (MoreTransitions finish
        (MoreTransitions retire (MoreTransitions remove NoTransitions)))))
    consume active atFinish permittedC backBegin = SeenRows {comp}
      (nativeChildBirthPermission (fst (nativeDecisions ins)) (snd (nativeDecisions ins)) scanKey owner child
        moving comp a b empty insertRan (backBegin permittedC))
      (backBegin permittedC) permittedC permittedD permittedE allowed childOnFinish childOnRetire
      (active ** trans (foreignLookupObserved (fst (nativeDecisions remove)) obs (snd (nativeDecisions remove)) owner
        (ORemove child) ORemoveTag e z apart removeRan)
        (trans (foreignLookupObserved (fst (nativeDecisions retire)) obs (snd (nativeDecisions retire)) owner
          (ORetire child) ORetireTag d e apart retireRan)
          (trans (fixedRegistryLookupDecision obs (fst (nativeDecisions finish)) owner (registry d)) atFinish))) apart
