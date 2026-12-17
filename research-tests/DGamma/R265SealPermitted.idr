module DGamma.R265SealPermitted

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R260CursorPairSplit
import DGamma.R265PairAligned
import DGamma.R265PairExternal
import DGamma.R265PairOrchestration
import DGamma.R265PairPermit
import DGamma.R265PairSafety
import DGamma.R265SealedStep
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the actual O/O diamond and call the native adjacent-suffix
||| replay on this very tape. No release or attachment premise is used.
public export
0 r265SealPermitted : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  {request : Action name key value world error} ->
  (view : R240SuffixHead (afterActionOccurrence (actualOccurrence (rootSite packet))) request) ->
  R265PairPermit nameEq keyEq root owner (actionBeforeState (actualOccurrence (rootSite packet))) (suffixHead view) ->
  R265SealedStep packet view
r265SealPermitted {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {root} {owner} {component}
    packet view permit =
  case r265PairOrchestration (locatedTransition (actualOccurrence (rootSite packet))) (suffixHead view)
    (locatedAction (actualOccurrence (rootSite packet))) permit of
    (rightPaper, distinct) => case r265PairSafety protocol nameEq keyEq (cursorTrace (rootCursor packet))
      (beforeActionOccurrence (actualOccurrence (rootSite packet)))
      (locatedTransition (actualOccurrence (rootSite packet))) (suffixHead view) (suffixRest view)
      (r260CursorPairSplit packet (suffixHead view) (suffixRest view) (suffixSplit view)) (cursorBundle (rootCursor packet))
      root owner component (locatedAction (actualOccurrence (rootSite packet))) permit of
        (safety ** earlyAligned) => seal rightPaper
          (orchestrationOrchestrationDiamondSpike nameEq keyEq protocol
            (locatedTransition (actualOccurrence (rootSite packet))) (suffixHead view) (r265PairAligned packet view)
            (PaperInsertStep (locatedAction (actualOccurrence (rootSite packet)))) rightPaper distinct safety earlyAligned)
  where
    0 seal : PaperOrchestrationStep (suffixHead view) ->
      LocalRelationalDiamond name key world error value nameEq keyEq
        (locatedTransition (actualOccurrence (rootSite packet))) (suffixHead view) -> R265SealedStep packet view
    seal rightPaper diamond = MkR265SealedStep rightPaper diamond
      (adjacentSwapSuffixSpike nameEq keyEq protocol (cursorTrace (rootCursor packet))
        (beforeActionOccurrence (actualOccurrence (rootSite packet)))
        (locatedTransition (actualOccurrence (rootSite packet))) (suffixHead view) (suffixRest view)
        (r260CursorPairSplit packet (suffixHead view) (suffixRest view) (suffixSplit view)) (cursorBundle (rootCursor packet)) diamond
        (r265PairExternal nameEq keyEq root owner (locatedTransition (actualOccurrence (rootSite packet))) (suffixHead view)
          component (locatedAction (actualOccurrence (rootSite packet))) diamond permit))
