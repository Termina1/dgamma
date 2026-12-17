module DGamma.L2R101ObserveOriginalCuts

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R6ForcedScan
import DGamma.L2R32PhysicalCuts
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketSlot
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R101CheckedWord
import DGamma.L2R101ChildLookup
import DGamma.L2R101ChildMark
import DGamma.L2R101ControlSourceReads
import DGamma.L2R101CursorControls
import DGamma.L2R101GrammarRequests
import DGamma.L2R101ObserveChildCuts
import DGamma.L2R101ObservedChildCut
import DGamma.L2R101ObserveGrammarCuts
import DGamma.L2R101PlanAtCut
import DGamma.L2R101ReadCheckedWord

%default total
%unbound_implicits off

||| Use a supplied exact request equation on the literal ORIGINAL core.
||| The checked edges, both owner reads, and all release facts are derived.
export
0 observeOriginalCuts : (ne : DecEq Nat) -> (ke : DecEq Bool) ->
  (seed, child : Component Bool (\_ => Unit) Unit String) -> (0 empty : EmptyChildPayload child) ->
  {0 a, z : SystemState Nat Bool (\_ => Unit) Unit String} -> {0 tape : Transitions a z} ->
  {root : Nat} -> {moving : Component Bool (\_ => Unit) Unit String} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {ordinal : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) ordinal) ->
  (0 oldWord : nativeRequests (cutSuffix cut) = (OInsert 5 (ChildOf 2) child, OInsertTag) :: cursorControls (Just OwnerBegin)) ->
  (0 grammar : OriginalSuffixGrammar (afterActionOccurrence birth)) ->
  NativeCutFacts (ObservedChildCut ne ke seed child) (cutPrefix cut)
    (appendTransitions (cutSuffix cut) (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)))
observeOriginalCuts ne ke seed child empty {root} {moving} birth cut oldWord grammar =
  observeChildCuts ne ke seed child empty (cutPrefix cut) (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth))
    (planAtCut False root moving child) (replace {p = CheckedWord (cutSuffix cut)} oldWord (readCheckedWord (cutSuffix cut))) ()
    (\past => NativeCutStep (rootQuiet (locatedAction birth))
      (observeGrammarCuts ne ke seed child (appendTransitions past (MoreTransitions (locatedTransition birth) NoTransitions))
        (readCheckedWord (afterActionOccurrence birth)) (grammarRequests grammar)))
  where
    0 rootQuiet : {0 action : Action Nat Bool (\_ => Unit) Unit String} ->
      (0 eq : action = OInsert root Root moving) ->
      (ownChildReleaseStep ne ke seed (actionBeforeState birth) action = False,
        ControlSourceReads ne child (actionBeforeState birth) action)
    rootQuiet Refl = (Refl, ())
