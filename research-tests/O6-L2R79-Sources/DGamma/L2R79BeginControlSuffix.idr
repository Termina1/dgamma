module DGamma.L2R79BeginControlSuffix

import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2SmallStates
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R13PacketEndpointTransport
import DGamma.L2R75NativeRequests
import DGamma.L2R76SnapshotSuffixAction
import DGamma.L2R76SyncActualSuffixes
import DGamma.L2R78Child5RetiredAtNativeEdge
import DGamma.L2R79BeginPairedRetire
import DGamma.L2R79BeginPairedRemove

%default total
%unbound_implicits off

||| First compare each pair of native controls, including the actual
||| retired-row observations. Only then synchronize the reached suffixes.
export
0 beginControlSuffix :
  {a, b, c, d, e, f, g, h : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (lr : Transition a b) -> (rr : Transition c d) -> (ld : Transition b e) -> (rd : Transition d f) ->
  (ls : Transitions e g) -> (rs : Transitions f h) ->
  (0 lrOp : transitionAction lr = ORetire 5) -> (0 lrTag : transitionTag lr = ORetireTag) ->
  (0 rrOp : transitionAction rr = ORetire 5) -> (0 rrTag : transitionTag rr = ORetireTag) ->
  (0 ldOp : transitionAction ld = ORemove 5) -> (0 rdOp : transitionAction rd = ORemove 5) ->
  (0 allowed : All (\sig => SnapshotSuffixAction (fst sig)) (nativeRequests ls)) ->
  (0 requests : nativeRequests ls = nativeRequests rs) ->
  (0 before : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    5 (registry a) = Just (freshFiber (smallComponent False) (ChildOf 2))) ->
  (0 same : runtimeSnapshot a = runtimeSnapshot c) ->
  (runtimeSnapshot g = runtimeSnapshot h,
   SameExternalOrchestration (fst fixtureDictionaries)
     (MoreTransitions lr (MoreTransitions ld ls)) (MoreTransitions rr (MoreTransitions rd rs)))
beginControlSuffix {a} {c} lr rr ld rd ls rs lrOp lrTag rrOp rrTag ldOp rdOp allowed requests before same =
  case beginPairedRetire lr rr lrOp rrOp before other same of
    (retired, leftRet, rightRet) => case beginPairedRemove ld rd ldOp rdOp
      (child5RetiredAtNativeEdge lr lrOp lrTag before) (child5RetiredAtNativeEdge rr rrOp rrTag other) retired of
      (removed, leftRem, rightRem) => case syncActualSuffixes (fst fixtureDictionaries) ls rs allowed requests removed of
        (ends, order) => (ends, SkipLeftInternal lr (MoreTransitions ld ls) leftRet
          (SkipRightInternal rr (MoreTransitions rd rs) rightRet
            (SkipLeftInternal ld ls leftRem (SkipRightInternal rd rs rightRem order))))
  where
    0 other : lookupFiber @{fst fixtureDictionaries} {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      5 (registry c) = Just (freshFiber (smallComponent False) (ChildOf 2))
    other = trans (sym (extensionalLookup (snapshotIntoExtensional (fst fixtureDictionaries) a c same) 5)) before
