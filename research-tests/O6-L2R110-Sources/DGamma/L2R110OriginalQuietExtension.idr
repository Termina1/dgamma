module DGamma.L2R110OriginalQuietExtension

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R26WordBirth
import DGamma.L2R32PhysicalCuts
import DGamma.L2R72PhysicalCut
import DGamma.L2R74QuietExtension
import DGamma.L2R74ReleaseGuardFalse
import DGamma.L2R74ReleaseQuietCuts
import DGamma.L2R75NativeRequests
import DGamma.L2R108EmptyPayload
import DGamma.L2R108OriginalWord
import DGamma.L2R108RelocationStart
import DGamma.L2R108ReachedCore
import DGamma.L2R109OriginalAtCut
import DGamma.L2R109OriginalSuffixGrammar
import DGamma.L2R109ReadRequestedTape
import DGamma.L2R109RequestedTape
import DGamma.L2R109WholeRelocation
import DGamma.L2R110AppendQuietCuts
import DGamma.L2R110GrammarRequests
import DGamma.L2R110RequestedPacketQuiet
import DGamma.L2R110SuffixQuietCuts

%default total
%unbound_implicits off

||| The original read carries its own empty Child, uses the actual late
||| Root, and extends only through the recognized original suffix.
export
0 originalQuietExtension : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (0 grammar : OriginalSuffixGrammar (afterActionOccurrence birth)) ->
  QuietExtension ne ke (cutPrefix cut) tape
originalQuietExtension ne ke {z} {owner} {child} birth cut run grammar =
  case originalWord (originalCells (start (movedCore run))) of
    Element comp facts => MkQuietExtension physical (nativeTrailOfChain physical) (originalAtCut birth cut)
      (\seed => appendQuietCuts ne ke seed (cutPrefix cut) (cutSuffix cut) afterPacket
        (requestedPacketQuiet ne ke owner child seed comp (cutPrefix cut) (noDeclarations (snd facts))
          (replace {p = RequestedTape (cutSuffix cut)} (fst facts) (readRequestedTape (cutSuffix cut))))
        (\cursor => NativeCutStep (trans (cong (ownChildReleaseStep ne ke seed (actionBeforeState birth)) (locatedAction birth)) Refl)
          (suffixQuietCuts ne ke seed (appendTransitions cursor (MoreTransitions (locatedTransition birth) NoTransitions))
            (readRequestedTape (afterActionOccurrence birth)) (grammarRequests grammar))))
  where
    0 afterPacket : Transitions (actionBeforeState birth) z
    afterPacket = MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)

    0 physical : Transitions (cutState cut) z
    physical = appendTransitions (cutSuffix cut) afterPacket
