module DGamma.R236ReselectedSafety

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.R232ForcedTailExtension
import DGamma.R233PairSelection
import DGamma.R234OriginalDisposal
import DGamma.R236NativeTape
import DGamma.R236ReselectionGeometry
import DGamma.R236OpeningGeometry
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The unchanged right opening and the actual equal gap lengths force
||| the same end cut for the left bodies. No order witnesses are identified.
export
0 r236ReselectedLeftEndCount :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  {old : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run} ->
  (picked : OriginalPairReselection name key world error value nameEq keyEq left right run old) ->
  transitionCount (prefixThroughBlock (decomposedBlock (reselected picked) left Here)) =
    transitionCount (prefixThroughBlock (decomposedBlock old left Here))
r236ReselectedLeftEndCount {name} {key} {world} {error} {value} {nameEq} {keyEq} {left} {right} {run} {old} picked =
  plusRightCancel (transitionCount (prefixThroughBlock freshLeft)) (transitionCount (prefixThroughBlock oldLeft))
    (transitionCount (betweenBlocks oldOrder))
    (trans (cong (transitionCount (prefixThroughBlock freshLeft) +) (sym (unchangedGap picked)))
      (trans (sym (r236OrderCutCount freshLeft freshRight (reselectedOrder picked)))
        (trans (r236SameOpeningCount freshRight oldRight) (r236OrderCutCount oldLeft oldRight oldOrder))))
  where
    0 oldLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left run
    oldLeft = decomposedBlock old left Here

    0 oldRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right run
    oldRight = decomposedBlock old right (There Here)

    0 freshLeft : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left run
    freshLeft = decomposedBlock (reselected picked) left Here

    0 freshRight : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right run
    freshRight = decomposedBlock (reselected picked) right (There Here)

    0 oldOrder : BlockBefore name key world error value nameEq keyEq run left right oldLeft oldRight
    oldOrder = decomposedBlocksFollowOrder old left right Here (There Here) (BeforeHere Here)

||| Recover the pre-left prefix and native left body of the reselected
||| member on the same global run, without comparing lifecycle proof fields.
export
0 r236DisposalLeftGeometry :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  {old : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run} ->
  (picked : OriginalPairReselection name key world error value nameEq keyEq left right run old) ->
  (the (cut : SystemState name key value world error ** Transitions a cut)
     (blockPreStart (decomposedBlock (reselected picked) left Here) ** traceBeforeBlock (decomposedBlock (reselected picked) left Here)) =
     (blockPreStart (decomposedBlock old left Here) ** traceBeforeBlock (decomposedBlock old left Here)),
   the (start : SystemState name key value world error ** finish : SystemState name key value world error ** Transitions start finish)
     (blockStart (decomposedBlock (reselected picked) left Here) ** blockEnd (decomposedBlock (reselected picked) left Here) **
       blockBody (decomposedBlock (reselected picked) left Here)) =
     (blockStart (decomposedBlock old left Here) ** blockEnd (decomposedBlock old left Here) ** blockBody (decomposedBlock old left Here)))
r236DisposalLeftGeometry {left} {old} picked =
  (r236SamePreOpening (decomposedBlock (reselected picked) left Here) (decomposedBlock old left Here),
   r236SameBodyAtEndCount (decomposedBlock (reselected picked) left Here) (decomposedBlock old left Here)
     (r236ReselectedLeftEndCount picked))

||| The original adjacent sanction yields real safety at the reselected
||| members. State and native tapes suffice; the old and new located record
||| objects, including their erased proof fields, are never equated.
export
0 r236SafetyAtReselected :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {left, right : name} ->
  {a, z : SystemState name key value world error} -> {run : Transitions a z} ->
  {old : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] run} ->
  {premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq run} ->
  (distinct : Not (left = right)) ->
  (safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq
    (MkAdjacentActorOrderSwap [] left right [] Refl Refl distinct) run old premises) ->
  (picked : OriginalPairReselection name key world error value nameEq keyEq left right run old) ->
  AdjacentActorSwapSafety name key world error value protocol nameEq keyEq
    (MkAdjacentActorOrderSwap [] left right [] Refl Refl distinct) run (reselected picked) premises
r236SafetyAtReselected {name} {key} {world} {error} {value} {nameEq} {keyEq} {left} {right} {old} distinct safe picked =
  MkAdjacentActorSwapSafety Here (There Here) (BeforeHere Here) (reselectedOrder picked)
    (onBody right (sym (Builtin.snd (r236DisposalLeftGeometry picked)))
      (replace {p = \member => NoGeneratedChild right (blockBody (decomposedBlock old left member))}
        leftCanonical (safetyLeftDoesNotGenerateRight safe)))
    (onBody left (sym (Builtin.fst (r236DisposalRightGeometry picked))) (through (controls picked)))
    (replace {p = \state => CheckedEarlyApplication name key world error value nameEq keyEq state (LBegin right) LBeginTag}
      (sym (cong DPair.fst (Builtin.fst (r236DisposalLeftGeometry picked))))
      (replace {p = \member => CheckedEarlyApplication name key world error value nameEq keyEq
          (blockPreStart (decomposedBlock old left member)) (LBegin right) LBeginTag}
        leftCanonical (safetyRightOpeningEarly safe)))
    (trans (unchangedGap picked) (r236CanonicalAdjacentGap distinct safe))
  where
    0 leftCanonical : safetyLeftInOrder safe = Here
    leftCanonical = Builtin.fst (r233PairMemberCanonical distinct) (safetyLeftInOrder safe)

    0 onBody : (blocked : name) ->
      {x, y : (start : SystemState name key value world error ** finish : SystemState name key value world error ** Transitions start finish)} ->
      x = y -> NoGeneratedChild blocked (DPair.snd (DPair.snd x)) -> NoGeneratedChild blocked (DPair.snd (DPair.snd y))
    onBody blocked Refl childFree = childFree

    0 through : {history : List name} ->
      (found : OriginalDisposal name key world error value nameEq keyEq right history
        (traceAfterBlock (decomposedBlock old right (There Here)))) ->
      NoGeneratedChild left (appendTransitions (blockBody (decomposedBlock old right (There Here))) (r234DisposalPrefix found))
    through found = noChildThroughControls (blockBody (decomposedBlock old right (There Here)))
      (replace {p = \member => NoGeneratedChild left (blockBody (decomposedBlock old right member))}
        (Builtin.snd (r233PairMemberCanonical distinct) (safetyRightInOrder safe)) (safetyRightDoesNotGenerateLeft safe))
      (Fired nameEq keyEq (ORetire (disposalRoot found)) ORetireTag (disposalRetire found)) Refl
      (Fired nameEq keyEq (ORemove (disposalRoot found)) ORemoveTag (disposalRemove found)) Refl
