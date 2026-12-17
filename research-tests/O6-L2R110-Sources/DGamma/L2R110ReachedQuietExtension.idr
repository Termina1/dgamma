module DGamma.L2R110ReachedQuietExtension

import Data.List
import Data.List.Quantifiers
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
import DGamma.L2R108OldRequestWord
import DGamma.L2R108ReachedCore
import DGamma.L2R109OriginalSuffixGrammar
import DGamma.L2R109ReadRequestedTape
import DGamma.L2R109ReplayedSuffix
import DGamma.L2R109RequestedHead
import DGamma.L2R109RequestedTape
import DGamma.L2R109SuffixRequest
import DGamma.L2R109WholeRelocation
import DGamma.L2R110AppendQuietCuts
import DGamma.L2R110GrammarRequests
import DGamma.L2R110RequestedPacketQuiet
import DGamma.L2R110SuffixQuietCuts

%default total
%unbound_implicits off

||| Use the reached packet's own literal Child declaration guard. The
||| reached suffix runs at different states; only its request grammar is
||| transported, then interpreted at each of its actual native cells.
export
0 reachedQuietExtension : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  {a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  {owner, child, root : name} -> {moving : Component key value world error} ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (run : WholeRelocation owner child root moving birth cut prior) ->
  (0 grammar : OriginalSuffixGrammar (afterActionOccurrence birth)) ->
  (0 empty : dependencies (componentProvisions (selectedChild (movedCore run))) = []) ->
  QuietExtension ne ke (cutPrefix cut) (wholeTape run)
reachedQuietExtension {name} {key} {world} {error} {value} ne ke {a} {owner} {child} {root} {moving} birth cut run grammar empty =
  MkQuietExtension physical (nativeTrailOfChain physical) (sym (wholeSplice run))
    (\seed => appendQuietCuts ne ke seed (cutPrefix cut) (reachedCore (movedCore run)) (suffixTape (continued run))
      (rootAndPacket seed (replace {p = RequestedTape (reachedCore (movedCore run))}
        (reachedRequests (movedCore run)) (readRequestedTape (reachedCore (movedCore run)))))
      (\cursor => suffixQuietCuts ne ke seed cursor (readRequestedTape (suffixTape (continued run)))
        (replace {p = All (\req => SuffixRequest (fst req) (snd req))} (suffixSameWord (continued run)) (grammarRequests grammar))))
  where
    0 physical : Transitions (cutState cut) (suffixDestination (continued run))
    physical = appendTransitions (reachedCore (movedCore run)) (suffixTape (continued run))

    0 rootAndPacket : (seed : Component key value world error) ->
      RequestedTape (reachedCore (movedCore run))
        ((OInsert root Root moving, OInsertTag) :: oldRequestWord owner child (selectedChild (movedCore run))) ->
      ReleaseQuietCuts ne ke seed (cutPrefix cut) (reachedCore (movedCore run))
    rootAndPacket seed word = onRequestedHead word (\edge, rest, label, _, packet, split =>
      replace {p = ReleaseQuietCuts ne ke seed (cutPrefix cut)} split
        (NativeCutStep (trans (cong (ownChildReleaseStep ne ke seed (cutState cut)) label) Refl)
          (requestedPacketQuiet ne ke owner child seed (selectedChild (movedCore run))
            (appendTransitions (cutPrefix cut) (MoreTransitions edge NoTransitions)) empty packet)))
