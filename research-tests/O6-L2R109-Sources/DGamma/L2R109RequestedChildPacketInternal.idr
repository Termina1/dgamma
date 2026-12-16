module DGamma.L2R109RequestedChildPacketInternal

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R91FixedRegistryLookupDecision
import DGamma.L2R108NativeDecisions
import DGamma.L2R108OldRequestWord
import DGamma.L2R108CheckedOnCell
import DGamma.L2R108OwnerChildDistinct
import DGamma.L2R108ChildBornLookup
import DGamma.L2R108ForeignLookupObserved
import DGamma.L2R108ChildRetiredLookup
import DGamma.L2R109RequestedTape
import DGamma.L2R109RequestedHead
import DGamma.L2R109FivePacketInternal

%default total
%unbound_implicits off

||| At either copy of the physical packet the actual checked birth and
||| owner controls retain the child row; its actual Retire replaces it.
||| Thus both child controls are internal under the observer's decisions.
export
0 requestedChildPacketInternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (observe : DecEq name) -> (owner, child : name) -> (comp : Component key value world error) ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  RequestedTape tape (oldRequestWord owner child comp) -> NoRootOrchestration observe tape
requestedChildPacketInternal {name} {key} {world} {error} {value} observe owner child comp {a} cells =
  onRequestedHead cells (\ins, t1, il, it, more1, s1 =>
    onRequestedHead more1 (\begin, t2, bl, bt, more2, s2 =>
      onRequestedHead more2 (\finish, t3, fl, ft, more3, s3 =>
        onRequestedHead more3 (\retire, t4, tl, tt, more4, s4 =>
          onRequestedHead more4 (\remove, t5, ml, mt, more5, s5 => case more5 of
            RequestsEnd => replace {p = NoRootOrchestration observe}
              (trans (cong (MoreTransitions ins) (trans (cong (MoreTransitions begin)
                (trans (cong (MoreTransitions finish) (trans (cong (MoreTransitions retire) s5) s4)) s3)) s2)) s1)
              (build ins begin finish retire remove il it bl bt fl ft tl tt ml))))))
  where
    0 build : {0 b, c, d, e, end : SystemState name key value world error} ->
      (ins : Transition a b) -> (begin : Transition b c) -> (finish : Transition c d) ->
      (retire : Transition d e) -> (remove : Transition e end) ->
      (0 il : transitionAction ins = OInsert child (ChildOf owner) comp) -> (0 it : transitionTag ins = OInsertTag) ->
      (0 bl : transitionAction begin = LBegin owner) -> (0 bt : transitionTag begin = LBeginTag) ->
      (0 fl : transitionAction finish = LAdvance owner) -> (0 ft : transitionTag finish = LFinishTag) ->
      (0 tl : transitionAction retire = ORetire child) -> (0 tt : transitionTag retire = ORetireTag) ->
      (0 ml : transitionAction remove = ORemove child) ->
      NoRootOrchestration observe (MoreTransitions ins (MoreTransitions begin (MoreTransitions finish
        (MoreTransitions retire (MoreTransitions remove NoTransitions)))))
    build {b} {c} {d} {e} ins begin finish retire remove il it bl bt fl ft tl tt ml =
      fivePacketInternal observe owner child comp ins begin finish retire remove il bl fl tl ml atRetire atRemove
      where
        0 apart : Not (owner = child)
        apart = ownerChildDistinct (fst (nativeDecisions ins)) (snd (nativeDecisions ins)) owner child comp a b
          (checkedOnCell ins (OInsert child (ChildOf owner) comp) OInsertTag il it)

        0 atBirth : lookupFiber @{observe} {name} {key} {world} {error} {value} child (registry b) = Just (freshFiber comp (ChildOf owner))
        atBirth = checkedChildBirthLookup (fst (nativeDecisions ins)) observe (snd (nativeDecisions ins)) owner child comp a b
          (checkedOnCell ins (OInsert child (ChildOf owner) comp) OInsertTag il it)

        0 atRetire : lookupFiber @{observe} {name} {key} {world} {error} {value} child (registry d) = Just (freshFiber comp (ChildOf owner))
        atRetire = trans (foreignLookupObserved (fst (nativeDecisions finish)) observe (snd (nativeDecisions finish)) child
          (LAdvance owner) LFinishTag c d (\same => apart (sym same)) (checkedOnCell finish (LAdvance owner) LFinishTag fl ft))
          (trans (foreignLookupObserved (fst (nativeDecisions begin)) observe (snd (nativeDecisions begin)) child
            (LBegin owner) LBeginTag b c (\same => apart (sym same)) (checkedOnCell begin (LBegin owner) LBeginTag bl bt)) atBirth)

        0 atRemove : lookupFiber @{observe} {name} {key} {world} {error} {value} child (registry e) = Just (retireFiber (freshFiber comp (ChildOf owner)))
        atRemove = checkedChildRetireLookup (fst (nativeDecisions retire)) observe (snd (nativeDecisions retire)) child
          (freshFiber comp (ChildOf owner)) d e
          (trans (fixedRegistryLookupDecision (fst (nativeDecisions retire)) observe child (registry d)) atRetire)
          (checkedOnCell retire (ORetire child) ORetireTag tl tt)
