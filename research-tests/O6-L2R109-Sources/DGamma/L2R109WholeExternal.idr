module DGamma.L2R109WholeExternal

import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72CommonExternalPrefix
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R108OldRequestWord
import DGamma.L2R108EmptyPayload
import DGamma.L2R108OriginalWord
import DGamma.L2R108RelocationStart
import DGamma.L2R108ReachedCore
import DGamma.L2R109OriginalAtCut
import DGamma.L2R109ReadRequestedTape
import DGamma.L2R109RequestedTape
import DGamma.L2R109CrossedRequestedExternal
import DGamma.L2R109ReplayedSuffix

%default total
%unbound_implicits off

||| External observations on the whole originals/reached tapes: unchanged
||| physical prefix, the one matched Root crossing, then paired suffix.
export
0 wholeExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 a, z : SystemState name key value world error} -> {0 tape : Transitions a z} ->
  (owner, child, root : name) -> (moving : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert root Root moving) tape) -> {0 k : Nat} ->
  (cut : PhysicalCut (beforeActionOccurrence birth) k) ->
  {0 prior : DGamma.CP3.AvailabilityTrace name key world error value (beforeActionOccurrence birth)} ->
  (core : ReachedCore owner child root moving (locatedTransition birth) cut prior) ->
  (suffix : ReplayedSuffix (afterActionOccurrence birth) (reachedState core)) -> (observe : DecEq name) ->
  SameExternalOrchestration observe tape (appendTransitions (cutPrefix cut) (appendTransitions (reachedCore core) (suffixTape suffix)))
wholeExternal {tape} owner child root moving birth cut core suffix observe =
  case originalWord (originalCells (start core)) of
    Element oldComp evidence => replace {p = \run => SameExternalOrchestration observe run
      (appendTransitions (cutPrefix cut) (appendTransitions (reachedCore core) (suffixTape suffix)))}
      (originalAtCut birth cut)
      (commonExternalPrefix observe (cutPrefix cut)
        (appendTransitions (cutSuffix cut) (MoreTransitions (locatedTransition birth) (afterActionOccurrence birth)))
        (appendTransitions (reachedCore core) (suffixTape suffix))
        (crossedRequestedExternal observe owner child root moving oldComp (selectedChild core) (cutSuffix cut)
          (locatedTransition birth) (locatedAction birth) (afterActionOccurrence birth) (suffixTape suffix)
          (replace {p = RequestedTape (cutSuffix cut)} (fst evidence) (readRequestedTape (cutSuffix cut)))
          (replace {p = RequestedTape (reachedCore core)} (reachedRequests core) (readRequestedTape (reachedCore core)))
          (suffixSameExternal suffix observe)))
