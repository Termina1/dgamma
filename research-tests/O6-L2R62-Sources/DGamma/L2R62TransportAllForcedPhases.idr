module DGamma.L2R62TransportAllForcedPhases

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R6Anchors
import DGamma.L2R6Phase
import DGamma.L2R26WordBirth
import DGamma.L2R31CausalAnchor
import DGamma.L2R32PrefixCausality
import DGamma.L2R35LeafSuffix
import DGamma.L2R60CheckedPhasedLifeMotion
import DGamma.L2R62LeafRootEntryMembership

%default total
%unbound_implicits off

||| For every actual old catalog member, preserve its membership and
||| forcedness on the exact new tape. The original phase and reached
||| phase are each produced at the same entry and share the anchor;
||| their distinct physical tapes and phase proofs are not equated.
export
0 transportAllForcedPhases : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (comp : Component key value world error) ->
  {first, cut, oldEnd, newEnd : SystemState name key value world error} -> {0 oldRoster, newRoster : List name} ->
  (past : Transitions first cut) ->
  (old : EmptyLeafLife ne ke oldRoster cut oldEnd) -> (new : EmptyLeafLife ne ke newRoster cut newEnd) ->
  (0 verified : CheckedPhasedLifeMotion ne ke past old new) ->
  (entry : RootCatalogEntry name key world error value) ->
  (0 beforeMember : Elem entry (scanRootCatalog 0 (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke old))))) ->
  (Elem entry (scanRootCatalog 0 (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke new)))),
   ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke old))) (catalogOrdinal entry) ->
     ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke new))) (catalogOrdinal entry),
   ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke new))) (catalogOrdinal entry) ->
     ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke old))) (catalogOrdinal entry),
   ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke old))) (catalogOrdinal entry) ->
     ForcedRootPhase name key world error value ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke new))) entry,
   ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke new))) (catalogOrdinal entry) ->
     ForcedRootPhase name key world error value ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke old))) entry,
   anchorOf ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke old))) (catalogOrdinal entry) =
     anchorOf ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke new))) (catalogOrdinal entry))
transportAllForcedPhases {name} {key} {world} {error} {value} ne ke comp {first} {cut} {oldEnd} {newEnd} past old new verified entry beforeMember =
  (reachedMember, forward, backward,
   \forced => lifeMotionNewPhase verified entry reachedMember (forward forced),
   \forced => lifeMotionOldPhase verified entry beforeMember (backward forced),
   lifeMotionAnchor verified entry baseMember)
  where
    0 baseMember : Elem entry (scanRootCatalog 0 (nativeTrailOfChain past))
    baseMember = fst (leafRootEntryMembership ne ke comp past old entry) beforeMember

    0 reachedMember : Elem entry (scanRootCatalog 0 (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke new))))
    reachedMember = snd (leafRootEntryMembership ne ke comp past new entry) baseMember

    0 early : LT (catalogOrdinal entry) (transitionCount past)
    early = catalogBirthBeforeEnd (nativeTrailOfChain past) entry baseMember

    0 bridge : {0 end : SystemState name key value world error} -> {0 roster : List name} ->
      (life : EmptyLeafLife ne ke roster cut end) ->
      (ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke life))) (catalogOrdinal entry) ->
         ForcedOnTrace ne ke (nativeTrailOfChain past) (catalogOrdinal entry),
       ForcedOnTrace ne ke (nativeTrailOfChain past) (catalogOrdinal entry) ->
         ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke life))) (catalogOrdinal entry))
    bridge life = nativePrefixForceAgreement ne ke comp (nativeTrailOfChain past) (nativeTrailOfChain (leafLifeTrace ne ke life))
      (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke life))) (catalogOrdinal entry) early

    0 forward : ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke old))) (catalogOrdinal entry) ->
      ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke new))) (catalogOrdinal entry)
    forward f = snd (bridge new) (fst (bridge old) f)

    0 backward : ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke new))) (catalogOrdinal entry) ->
      ForcedOnTrace ne ke (nativeTrailOfChain (appendTransitions past (leafLifeTrace ne ke old))) (catalogOrdinal entry)
    backward f = snd (bridge old) (fst (bridge new) f)
