module DGamma.L2R110FiveQuietCuts

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R32PhysicalCuts
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R108NativeDecisions
import DGamma.L2R108CheckedOnCell
import DGamma.L2R110EmptyRemoveGuard
import DGamma.L2R110RetiredChildLookup

%default total
%unbound_implicits off

||| All five actual cuts of one packet, including the Remove source.
||| Use the literal component of this copy, not a component from its peer.
export
0 fiveQuietCuts : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (owner, child : name) ->
  (seed, comp : Component key value world error) ->
  {first, a, b, c, d, e, z : SystemState name key value world error} -> (past : Transitions first a) ->
  (ins : Transition a b) -> (begin : Transition b c) -> (finish : Transition c d) ->
  (retire : Transition d e) -> (remove : Transition e z) ->
  (0 il : transitionAction ins = OInsert child (ChildOf owner) comp) -> (0 it : transitionTag ins = OInsertTag) ->
  (0 bl : transitionAction begin = LBegin owner) -> (0 bt : transitionTag begin = LBeginTag) ->
  (0 fl : transitionAction finish = LAdvance owner) -> (0 ft : transitionTag finish = LFinishTag) ->
  (0 tl : transitionAction retire = ORetire child) -> (0 tt : transitionTag retire = ORetireTag) ->
  (0 ml : transitionAction remove = ORemove child) -> (0 empty : dependencies (componentProvisions comp) = []) ->
  ReleaseQuietCuts ne ke seed past (MoreTransitions ins (MoreTransitions begin (MoreTransitions finish
    (MoreTransitions retire (MoreTransitions remove NoTransitions)))))
fiveQuietCuts ne ke owner child seed comp {a} {b} {c} {d} {e} past ins begin finish retire remove il it bl bt fl ft tl tt ml empty =
  NativeCutStep (trans (cong (ownChildReleaseStep ne ke seed a) il) Refl)
    (NativeCutStep (trans (cong (ownChildReleaseStep ne ke seed b) bl) Refl)
      (NativeCutStep (trans (cong (ownChildReleaseStep ne ke seed c) fl) Refl)
        (NativeCutStep (trans (cong (ownChildReleaseStep ne ke seed d) tl) Refl)
          (NativeCutStep (trans (cong (ownChildReleaseStep ne ke seed e) ml)
            (emptyRemoveGuard ne ke owner child seed comp e empty resident)) NativeCutEnd))))
  where
    0 resident : lookupFiber @{ne} child (registry e) = Just (retireFiber (freshFiber comp (ChildOf owner)))
    resident = retiredChildLookup ne (fst (nativeDecisions ins)) (fst (nativeDecisions begin))
      (fst (nativeDecisions finish)) (fst (nativeDecisions retire)) (snd (nativeDecisions ins))
      (snd (nativeDecisions begin)) (snd (nativeDecisions finish)) (snd (nativeDecisions retire)) owner child comp a b c d e
      (checkedOnCell ins (OInsert child (ChildOf owner) comp) OInsertTag il it)
      (checkedOnCell begin (LBegin owner) LBeginTag bl bt)
      (checkedOnCell finish (LAdvance owner) LFinishTag fl ft)
      (checkedOnCell retire (ORetire child) ORetireTag tl tt)
