module DGamma.R233RepairEvidence

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R221BABlockFields
import DGamma.R221PairReadSupport
import DGamma.R222MacroOccurrence
import DGamma.R222MacroEndpoint
import DGamma.R223ReturnedReplay
import DGamma.R231Cut16Body
import DGamma.R232ForcedTailExtension
import DGamma.R232RepairedCut
import DGamma.R232RepairPositiveRead
import DGamma.R233TypedBody
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The two promoted controls are *inside* the newly selected source
||| body, at body slots 5/6 (whole-run 16/17) after the checked birth.
export
0 r233SourceDisposal :
  ((hit : LocatedActionOccurrence (ORetire 2) (licensedTrace r213PairPlan) **
    (locatedActionOrdinal hit = 16, transitionTag (locatedTransition hit) = ORetireTag)),
   (hit : LocatedActionOccurrence (ORemove 2) (licensedTrace r213PairPlan) **
    (locatedActionOrdinal hit = 17, transitionTag (locatedTransition hit) = ORemoveTag)))
r233SourceDisposal =
  (r233ReadBlockPayload (licensedTrace r213PairPlan) repairedRightBlock (FS (FS (FS (FS (FS FZ)))))
      16 (ORetire 2) ORetireTag Refl Refl,
   r233ReadBlockPayload (licensedTrace r213PairPlan) repairedRightBlock (FS (FS (FS (FS (FS (FS FZ))))))
      17 (ORemove 2) ORemoveTag Refl Refl)

||| Read the corresponding real controls inside the reached right body,
||| not in a second evaluator run or by searching the external action word.
export
0 r233ReachedDisposal :
  ((hit : LocatedActionOccurrence (ORetire 6) (licensedTrace (DPair.snd r220BAPlan)) **
    (locatedActionOrdinal hit = 8, transitionTag (locatedTransition hit) = ORetireTag)),
   (hit : LocatedActionOccurrence (ORemove 6) (licensedTrace (DPair.snd r220BAPlan)) **
    (locatedActionOrdinal hit = 9, transitionTag (locatedTransition hit) = ORemoveTag)))
r233ReachedDisposal =
  (r233ReadBlockPayload (licensedTrace (DPair.snd r220BAPlan)) r221BABlock0 (FS (FS (FS (FS (FS FZ)))))
      8 (ORetire 6) ORetireTag Refl Refl,
   r233ReadBlockPayload (licensedTrace (DPair.snd r220BAPlan)) r221BABlock0 (FS (FS (FS (FS (FS (FS FZ))))))
      9 (ORemove 6) ORemoveTag Refl Refl)

||| Exercise the actual R223 reference boundary at the two new source
||| body reads. The returned occurrences come from toMacroRight, not
||| from the independent comparator readings on the reached body.
export
0 r233PromotedMacroControls :
  ((hit : LocatedActionOccurrence (ORetire 6) (licensedTrace (DPair.snd r220BAPlan)) **
    (locatedActionOrdinal hit = 8, transitionTag (locatedTransition hit) = ORetireTag)),
   (hit : LocatedActionOccurrence (ORemove 6) (licensedTrace (DPair.snd r220BAPlan)) **
    (locatedActionOrdinal hit = 9, transitionTag (locatedTransition hit) = ORemoveTag)))
r233PromotedMacroControls = assemble (macroEdgeOccurrences r223R214ReferenceBoundary)
  r233SourceDisposal r233ReachedDisposal
  (positions (transitionCount (traceBeforeBlock repairedRightBlock)) (actorBlockTransitionCount repairedRightBlock)
    (transitionCount (traceBeforeBlock r221BABlock0))
    (Builtin.fst (Builtin.snd (Builtin.snd (Builtin.snd repairedRightNativeRead))))
    (Builtin.fst (Builtin.snd (Builtin.snd (Builtin.snd (Builtin.snd repairedRightNativeRead)))))
    (Builtin.fst r221BABlockPositions) (Builtin.snd repairedRightPositionLaw))
  where
    0 positions : (start, width, dest : Nat) -> start = 10 -> width = 8 -> dest = 2 ->
      ((k : Nat) -> LT k width -> renameForward r220PositionSwap (start + k) = dest + k) ->
      (renameForward r220PositionSwap 16 = 8, renameForward r220PositionSwap 17 = 9)
    positions start width dest src size dst forward = (at 6 (lteReflectsLTE 7 8 Refl), at 7 (lteReflectsLTE 8 8 Refl))
      where
        0 at : (k : Nat) -> LT k 8 -> renameForward r220PositionSwap (10 + k) = 2 + k
        at k bounded = trans (cong (\p => renameForward r220PositionSwap (p + k)) (sym src))
          (trans (forward k (replace {p = LT k} (sym size) bounded)) (cong (+ k) dst))

    0 retain : {hitType : Type} -> {at, tagged, corroborated : hitType -> Type} ->
      (hit : hitType ** (at hit, tagged hit, corroborated hit)) -> (hit : hitType ** (at hit, tagged hit))
    retain (hit ** (ordinal, tag, agreement)) = (hit ** (ordinal, tag))

    0 assemble : {first, sourceFinal, reachedFinal : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      {source : Transitions first sourceFinal} -> {reached : Transitions first reachedFinal} ->
      MacroOccurrenceTransport Nat ToyKey ToyRuntime String ToyValue r220NameSwap r220PositionSwap source reached ->
      ((hit : LocatedActionOccurrence (ORetire 2) source **
        (locatedActionOrdinal hit = 16, transitionTag (locatedTransition hit) = ORetireTag)),
       (hit : LocatedActionOccurrence (ORemove 2) source **
        (locatedActionOrdinal hit = 17, transitionTag (locatedTransition hit) = ORemoveTag))) ->
      ((hit : LocatedActionOccurrence (ORetire 6) reached **
        (locatedActionOrdinal hit = 8, transitionTag (locatedTransition hit) = ORetireTag)),
       (hit : LocatedActionOccurrence (ORemove 6) reached **
        (locatedActionOrdinal hit = 9, transitionTag (locatedTransition hit) = ORemoveTag))) ->
      (renameForward r220PositionSwap 16 = 8, renameForward r220PositionSwap 17 = 9) ->
      ((hit : LocatedActionOccurrence (ORetire 6) reached **
        (locatedActionOrdinal hit = 8, transitionTag (locatedTransition hit) = ORetireTag)),
       (hit : LocatedActionOccurrence (ORemove 6) reached **
        (locatedActionOrdinal hit = 9, transitionTag (locatedTransition hit) = ORemoveTag)))
    assemble edge (retired, removed) (reachedRetired, reachedRemoved) (retireAt, removeAt) =
      (retain (r233MacroControlAt r220NameSwap r220PositionSwap edge 16 8 ORetireTag retired reachedRetired Refl retireAt),
       retain (r233MacroControlAt r220NameSwap r220PositionSwap edge 17 9 ORemoveTag removed reachedRemoved Refl removeAt))

||| Transport the actual root 2 birth from the cut-16 body through the
||| exact promoted control append. No old full-right witness is consumed.
export
0 r233ExtendedRootBirth :
  (hit : LocatedActionOccurrence (OInsert 2 Root providerComponent) (blockBody repairedRightBlock) **
    locatedActionOrdinal hit = 4)
r233ExtendedRootBirth = extend (blockBody cut16RightBlock) cut16RightSuffix
  (r233ReadNativePayload (blockBody cut16RightBlock) (FS (FS (FS (FS FZ))))
    (OInsert 2 Root providerComponent) OInsertTag Refl)
  where
    0 extend : {first, middle, last : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (before : Transitions first middle) -> (after : Transitions middle last) ->
      (old : LocatedActionOccurrence (OInsert 2 Root providerComponent) before **
        (locatedActionOrdinal old = 4, transitionTag (locatedTransition old) = OInsertTag)) ->
      (hit : LocatedActionOccurrence (OInsert 2 Root providerComponent) (appendTransitions before after) **
        locatedActionOrdinal hit = 4)
    extend before after (old ** (ordinal, tag)) = case r233KeepOccurrenceOnAppend before after old of
      (hit ** (lifted, sameTag)) => (hit ** trans lifted ordinal)

||| The actual rho is fixed on all present initial names; each moved
||| name has a typed native birth in one of the *repaired* source bodies.
export
0 r233RepairedNameSupport :
  (((selected : Nat) -> (fiber : Fiber Nat ToyKey ToyValue ToyRuntime String) ->
    lookupFiber @{the (DecEq Nat) %search} selected (registry (r213PairCut 0)) = Just fiber ->
    renameForward r220NameSwap selected = selected),
   (selected : Nat) -> Not (renameForward r220NameSwap selected = selected) ->
    (parent : Parent Nat ** component : Component ToyKey ToyValue ToyRuntime String **
      Either
        (LocatedActionOccurrence (OInsert selected parent component)
          (blockBody (decomposedBlock repairedCutDecomposition 4 (safetyLeftInOrder repairedCutSafety))))
        (LocatedActionOccurrence (OInsert selected parent component)
          (blockBody (decomposedBlock repairedCutDecomposition 0 (safetyRightInOrder repairedCutSafety))))))
r233RepairedNameSupport = (Builtin.fst r221BoundaryNameSupport, moved)
  where
    0 moved : (selected : Nat) -> Not (renameForward r220NameSwap selected = selected) ->
      (parent : Parent Nat ** component : Component ToyKey ToyValue ToyRuntime String **
        Either (LocatedActionOccurrence (OInsert selected parent component) (blockBody r213PairLeftBlock))
               (LocatedActionOccurrence (OInsert selected parent component) (blockBody repairedRightBlock)))
    moved 0 changed = void (changed Refl)
    moved 1 changed = void (changed Refl)
    moved 2 changed = (Root ** providerComponent ** Right (DPair.fst r233ExtendedRootBirth))
    moved 3 changed = void (changed Refl)
    moved 4 changed = void (changed Refl)
    moved 5 changed = void (changed Refl)
    moved 6 changed = (Root ** providerComponent ** Left
      (DPair.fst (r233ReadNativePayload (blockBody r213PairLeftBlock) (FS (FS (FS (FS FZ))))
        (OInsert 6 Root providerComponent) OInsertTag Refl)))
    moved (S (S (S (S (S (S (S remaining))))))) changed = void (changed Refl)

||| Both final native windows cover all remaining edges. The fixed suffix
||| laws here are vacuous for a derived strict occurrence bound, not assumed.
export
0 r233FixedSuffixes :
  (({a : Action Nat ToyKey ToyValue ToyRuntime String} ->
    (hit : LocatedActionOccurrence a (licensedTrace r213PairPlan)) ->
      LTE (transitionCount (traceBeforeBlock repairedRightBlock) + actorBlockTransitionCount repairedRightBlock)
        (locatedActionOrdinal hit) -> macroRenameAction (renameForward r220NameSwap) a = a),
   ({a : Action Nat ToyKey ToyValue ToyRuntime String} ->
    (hit : LocatedActionOccurrence a (licensedTrace (DPair.snd r220BAPlan))) ->
      LTE (transitionCount (traceBeforeBlock r221BABlock4) + actorBlockTransitionCount r221BABlock4)
        (locatedActionOrdinal hit) -> macroRenameAction (renameBackward r220NameSwap) a = a))
r233FixedSuffixes =
  (r233FixedSuffixPastEnd (licensedTrace r213PairPlan)
    (transitionCount (traceBeforeBlock repairedRightBlock) + actorBlockTransitionCount repairedRightBlock)
    (cong2 (+) (Builtin.fst (Builtin.snd (Builtin.snd (Builtin.snd repairedRightNativeRead))))
      (Builtin.fst (Builtin.snd (Builtin.snd (Builtin.snd (Builtin.snd repairedRightNativeRead))))))
    (macroRenameAction (renameForward r220NameSwap)),
   r233FixedSuffixPastEnd (licensedTrace (DPair.snd r220BAPlan))
    (transitionCount (traceBeforeBlock r221BABlock4) + actorBlockTransitionCount r221BABlock4)
    (cong2 (+) (Builtin.fst (Builtin.snd (Builtin.snd r221BABlockPositions)))
      (cong S (Builtin.snd (Builtin.snd (Builtin.snd r221BABlockPositions)))))
    (macroRenameAction (renameBackward r220NameSwap)))

||| The two transports use genuinely moved names and physical positions.
export
0 r233NontrivialNames :
  (renameForward r220NameSwap 2 = 6, renameForward r220NameSwap 6 = 2,
   renameBackward r220NameSwap 2 = 6, renameBackward r220NameSwap 6 = 2,
   Not (renameForward r220NameSwap 2 = 2),
   renameForward r220PositionSwap 16 = 8, renameForward r220PositionSwap 17 = 9)
r233NontrivialNames = (Refl, Refl, Refl, Refl, (\same => case same of Refl impossible), Refl, Refl)
