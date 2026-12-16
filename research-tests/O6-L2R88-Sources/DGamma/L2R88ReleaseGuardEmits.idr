module DGamma.L2R88ReleaseGuardEmits

import Prelude.Interfaces
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R9OrdinalScan
import DGamma.L2R10ReleaseAgreement

%default total
%unbound_implicits off

||| A successful bounded guard at this exact native source and action
||| emits relative slot zero in the independent R9 ordinal scan.
export
0 releaseGuardEmits : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  (source : SystemState name key value world error) -> (op : Action name key value world error) ->
  (0 accepts : ownChildReleaseStep ne ke comp source op = True) -> ordinalAtAction ne ke comp source op = [0]
releaseGuardEmits ne ke comp source (OInsert _ _ _) accepts = absurd accepts
releaseGuardEmits ne ke comp source (ORetire _) accepts = absurd accepts
releaseGuardEmits ne ke comp source (LBegin _) accepts = absurd accepts
releaseGuardEmits ne ke comp source (LAdvance _) accepts = absurd accepts
releaseGuardEmits ne ke comp source (LDivert _) accepts = absurd accepts
releaseGuardEmits ne ke comp source (LUnload _) accepts = absurd accepts
releaseGuardEmits ne ke comp source (LLeave _) accepts = absurd accepts
releaseGuardEmits {name} {key} {world} {error} {value} ne ke comp source (ORemove child) accepts =
  row (lookupFiber {name} {key} {value} {world} {error} @{ne} child (registry source)) Refl accepts
  where
    0 overlap : (right, left : List key) -> (acc : Bool) ->
      foldl (\yes, k => yes || isYes (isElem @{ke} k right)) acc left =
      foldl (\yes, k => yes || elemDec @{ke} k right) acc left
    overlap right [] acc = Refl
    overlap right (k :: ks) acc = rewrite releaseScanAgrees ke k right in
      overlap right ks (acc || elemDec @{ke} k right)

    0 emits : (left, right : List key) -> (0 guard : any (\k => elemDec @{ke} k right) left = True) ->
      overlapOrdinals ke left right (any (\k => isYes (isElem @{ke} k right)) left) Refl = [0]
    emits left right guard = observe (any (\k => isYes (isElem @{ke} k right)) left) Refl
      (trans (overlap right left False) guard)
      where
        0 observe : (bit : Bool) -> (0 exact : any (\k => isYes (isElem @{ke} k right)) left = bit) ->
          (0 positive : bit = True) -> overlapOrdinals ke left right bit exact = [0]
        observe True exact positive = Refl
        observe False exact positive = absurd positive

    0 parent : (fiber : Fiber name key value world error) -> (p : Parent name) ->
      (0 exact : fiberParent fiber = p) ->
      (0 guard : childDeclaredOverlap ke comp p (fiberComponent fiber) = True) ->
      ordinalAtParent ke comp fiber p exact = [0]
    parent fiber Root exact guard = absurd guard
    parent fiber (ChildOf _) exact guard = emits
      (dependencies (componentProvisions (fiberComponent fiber))) (dependencies (componentProvisions comp)) guard

    0 row : (seen : Maybe (Fiber name key value world error)) ->
      (0 exact : lookupFiber {name} {key} {value} {world} {error} @{ne} child (registry source) = seen) ->
      (0 guard : foundChildOverlap ke comp seen = True) -> ordinalAtLookup ne ke comp child source seen exact = [0]
    row Nothing exact guard = absurd guard
    row (Just fiber) exact guard = parent fiber (fiberParent fiber) Refl guard
