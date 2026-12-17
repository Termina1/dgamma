module DGamma.L2R80YieldControlSuffix

import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R76SnapshotSuffixAction
import DGamma.L2R76SyncActualSuffixes
import DGamma.L2R75NativeRequests
import DGamma.L2R80YieldOrderQueries
import DGamma.L2R80YieldControlSnapshots

%default total
%unbound_implicits off

||| Source-aware classification of both actual Retire/Remove pairs and
||| synchronization of the two literal suffixes from the recovered ordered
||| agreement. No same-order assumption before Remove.
export
0 yieldControlSuffix :
  {a, b, c, d, e, f, g, h : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (lr : Transition a b) -> (rr : Transition c d) -> (ld : Transition b e) -> (rd : Transition d f) ->
  (ls : Transitions e g) -> (rs : Transitions f h) ->
  (0 lrOp : transitionAction lr = ORetire 5) -> (0 lrTag : transitionTag lr = ORetireTag) ->
  (0 rrOp : transitionAction rr = ORetire 5) -> (0 rrTag : transitionTag rr = ORetireTag) ->
  (0 ldOp : transitionAction ld = ORemove 5) -> (0 rdOp : transitionAction rd = ORemove 5) ->
  (root : Nat) -> (0 distinct : Not (root = 5)) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (base : List (Binding Nat (\_ => Fiber Nat Bool (\_ => Unit) Unit String))) ->
  (0 lrRows : bindings (registry a) = Bind root (freshFiber comp Root) :: Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) :: base) ->
  (0 rrRows : bindings (registry c) = Bind 5 (freshFiber (smallComponent False) (ChildOf 2)) :: Bind root (freshFiber comp Root) :: base) ->
  (0 rightFound : lookupFiber @{fst fixtureDictionaries} 5 (registry c) = Just (freshFiber (smallComponent False) (ChildOf 2))) ->
  (0 allowed : All (\sig => SnapshotSuffixAction (fst sig)) (nativeRequests ls)) ->
  (0 requests : nativeRequests ls = nativeRequests rs) ->
  (runtimeSnapshot g = runtimeSnapshot h,
   SameExternalOrchestration (fst fixtureDictionaries) (MoreTransitions lr (MoreTransitions ld ls)) (MoreTransitions rr (MoreTransitions rd rs)))
yieldControlSuffix {a} {c} lr rr ld rd ls rs lrOp lrTag rrOp rrTag ldOp rdOp root distinct comp base lrRows rrRows rightFound allowed requests =
  case yieldOrderQueries (fst fixtureDictionaries) (snd fixtureDictionaries) root 5 distinct Root (ChildOf 2)
    comp (smallComponent False) base (registry a) (registry c) lrRows rrRows of
    (lookups, _, _) => case yieldControlSnapshots lr rr ld rd lrOp lrTag rrOp rrTag ldOp rdOp root
      (\same => distinct (sym same)) comp base lrRows rrRows (trans (sym (lookups 5)) rightFound) rightFound of
      (removed, leftRet, rightRet, leftRem, rightRem) => case syncActualSuffixes (fst fixtureDictionaries) ls rs allowed requests removed of
        (ends, order) => (ends, SkipLeftInternal lr (MoreTransitions ld ls) leftRet
          (SkipRightInternal rr (MoreTransitions rd rs) rightRet
            (SkipLeftInternal ld ls leftRem (SkipRightInternal rd rs rightRem order))))
