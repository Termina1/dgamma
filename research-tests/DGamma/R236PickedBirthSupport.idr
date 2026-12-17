module DGamma.R236PickedBirthSupport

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
import DGamma.R220BATrajectory
import DGamma.R222MacroOccurrence
import DGamma.R231Cut16Body
import DGamma.R231Cut16Sanction
import DGamma.R232ForcedTailExtension
import DGamma.R233PairSelection
import DGamma.R233TypedBody
import DGamma.R234OriginalDisposal
import DGamma.R236NativeTape
import DGamma.R236ReselectionGeometry
import DGamma.R236ReselectedSafety
import DGamma.R236PickedMacroGeometry
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Transport an actual action occurrence along equality of its two
||| indexed native tapes, not along equality of labels or lengths.
export
0 r236OccurrenceOnPhysicalSlice :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {x, y : (start : SystemState name key value world error ** finish : SystemState name key value world error ** Transitions start finish)} ->
  {label : Action name key value world error} -> x = y ->
  LocatedActionOccurrence label (DPair.snd (DPair.snd y)) -> LocatedActionOccurrence label (DPair.snd (DPair.snd x))
r236OccurrenceOnPhysicalSlice Refl hit = hit

||| The only moved names, 2 and 6, have actual births in the recognized
||| bodies. The old right occurrence is embedded through the actual pair
||| of controls, then transported across literal right-slice equality.
export
0 r236PickedMovedBirths : (picked : R236Clip16Pick) -> (lm : Elem (the Nat 4) [4,0]) -> (rm : Elem (the Nat 0) [4,0]) ->
  (selected : Nat) -> Not (renameForward r220NameSwap selected = selected) ->
  (parent : Parent Nat ** component : Component ToyKey ToyValue ToyRuntime String **
    Either (LocatedActionOccurrence (OInsert selected parent component) (blockBody (decomposedBlock (reselected picked) 4 lm)))
      (LocatedActionOccurrence (OInsert selected parent component) (blockBody (decomposedBlock (reselected picked) 0 rm))))
r236PickedMovedBirths picked lm rm = assemble picked lm rm sixOnOldLeft twoOnOldRight
  where
    0 sixOnOldLeft : LocatedActionOccurrence (OInsert 6 Root providerComponent) (blockBody r213PairLeftBlock)
    sixOnOldLeft = DPair.fst (r233ReadNativePayload (blockBody r213PairLeftBlock) (FS (FS (FS (FS FZ))))
      (OInsert 6 Root providerComponent) OInsertTag Refl)

    0 twoOnOldRight : LocatedActionOccurrence (OInsert 2 Root providerComponent) (blockBody cut16RightBlock)
    twoOnOldRight = DPair.fst (r233ReadNativePayload (blockBody cut16RightBlock) (FS (FS (FS (FS FZ))))
      (OInsert 2 Root providerComponent) OInsertTag Refl)

    0 carry : (rel : Elem (the Nat 4) [4,0] -> Elem (the Nat 0) [4,0] -> Type) ->
      rel Here (There Here) -> (le : Elem 4 [4,0]) -> (ri : Elem 0 [4,0]) ->
      le = Here -> ri = There Here -> rel le ri
    carry rel actual _ _ Refl Refl = actual

    0 move : {a, b, c, d : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      {leftBody : Transitions a b} -> {rightBody : Transitions c d} ->
      LocatedActionOccurrence (OInsert 6 Root providerComponent) leftBody ->
      LocatedActionOccurrence (OInsert 2 Root providerComponent) rightBody ->
      (selected : Nat) -> Not (renameForward r220NameSwap selected = selected) ->
      (parent : Parent Nat ** component : Component ToyKey ToyValue ToyRuntime String **
        Either (LocatedActionOccurrence (OInsert selected parent component) leftBody)
          (LocatedActionOccurrence (OInsert selected parent component) rightBody))
    move six two 0 changed = void (changed Refl)
    move six two 1 changed = void (changed Refl)
    move six two 2 changed = (Root ** providerComponent ** Right two)
    move six two 3 changed = void (changed Refl)
    move six two 4 changed = void (changed Refl)
    move six two 5 changed = void (changed Refl)
    move six two 6 changed = (Root ** providerComponent ** Left six)
    move six two (S (S (S (S (S (S (S rest))))))) changed = void (changed Refl)

    0 assemble : {first, z : SystemState Nat ToyKey ToyValue ToyRuntime String} -> {run : Transitions first z} ->
      {old : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) [4,0] run} ->
      (chosen : OriginalPairReselection Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 0 run old) ->
      (le : Elem (the Nat 4) [4,0]) -> (ri : Elem (the Nat 0) [4,0]) ->
      LocatedActionOccurrence (OInsert 6 Root providerComponent) (blockBody (decomposedBlock old 4 Here)) ->
      LocatedActionOccurrence (OInsert 2 Root providerComponent) (blockBody (decomposedBlock old 0 (There Here))) ->
      (selected : Nat) -> Not (renameForward r220NameSwap selected = selected) ->
      (parent : Parent Nat ** component : Component ToyKey ToyValue ToyRuntime String **
        Either (LocatedActionOccurrence (OInsert selected parent component) (blockBody (decomposedBlock (reselected chosen) 4 le)))
          (LocatedActionOccurrence (OInsert selected parent component) (blockBody (decomposedBlock (reselected chosen) 0 ri))))
    assemble {old} chosen le ri six two = carry
      (\lm, rm => (selected : Nat) -> Not (renameForward r220NameSwap selected = selected) ->
        (parent : Parent Nat ** component : Component ToyKey ToyValue ToyRuntime String **
          Either (LocatedActionOccurrence (OInsert selected parent component) (blockBody (decomposedBlock (reselected chosen) 4 lm)))
            (LocatedActionOccurrence (OInsert selected parent component) (blockBody (decomposedBlock (reselected chosen) 0 rm)))))
      (move (r236OccurrenceOnPhysicalSlice (Builtin.snd (r236DisposalLeftGeometry chosen)) six)
        (r236OccurrenceOnPhysicalSlice (Builtin.fst (r236DisposalRightGeometry chosen))
          (DPair.fst (r233KeepOccurrenceOnAppend (blockBody (decomposedBlock old 0 (There Here))) (r234DisposalPrefix (controls chosen)) two))))
      le ri (Builtin.fst (r233PairMemberCanonical (actorDistinct r213PairSwap)) le)
        (Builtin.snd (r233PairMemberCanonical (actorDistinct r213PairSwap)) ri)

||| The forward suffix action law is derived at the recognized right
||| window: its own native remainder has no edge beyond that cut.
export
0 r236PickedForwardSuffix : (picked : R236Clip16Pick) -> (rm : Elem (the Nat 0) [4,0]) ->
  {a : Action Nat ToyKey ToyValue ToyRuntime String} -> (hit : LocatedActionOccurrence a (licensedTrace r213PairPlan)) ->
  LTE (transitionCount (traceBeforeBlock (decomposedBlock (reselected picked) 0 rm)) +
       actorBlockTransitionCount (decomposedBlock (reselected picked) 0 rm)) (locatedActionOrdinal hit) ->
  macroRenameAction (renameForward r220NameSwap) a = a
r236PickedForwardSuffix picked rm = carry
  (\member => {a : Action Nat ToyKey ToyValue ToyRuntime String} -> (hit : LocatedActionOccurrence a (licensedTrace r213PairPlan)) ->
    LTE (transitionCount (traceBeforeBlock (decomposedBlock (reselected picked) 0 member)) +
         actorBlockTransitionCount (decomposedBlock (reselected picked) 0 member)) (locatedActionOrdinal hit) ->
    macroRenameAction (renameForward r220NameSwap) a = a)
  (finish (decomposedBlock (reselected picked) 0 (There Here)) (Builtin.snd (Builtin.snd (Builtin.snd (r236PickedBands picked)))))
  rm (Builtin.snd (r233PairMemberCanonical (actorDistinct r213PairSwap)) rm)
  where
    0 carry : (rel : Elem (the Nat 0) [4,0] -> Type) -> rel (There Here) -> (ri : Elem 0 [4,0]) -> ri = There Here -> rel ri
    carry rel actual _ Refl = actual

    0 fullCut : {first, z : SystemState Nat ToyKey ToyValue ToyRuntime String} -> {run : Transitions first z} ->
      (selected : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 run) ->
      transitionCount (traceAfterBlock selected) = 0 ->
      transitionCount (traceBeforeBlock selected) + actorBlockTransitionCount selected = transitionCount run
    fullCut selected empty =
      trans (cong (transitionCount (traceBeforeBlock selected) +)
        (cong S (trans (sym (plusZeroRightNeutral (transitionCount (blockBody selected))))
          (trans (cong (transitionCount (blockBody selected) +) (sym empty))
            (sym (r236NativeAppendCount (blockBody selected) (traceAfterBlock selected)))))))
        (trans (sym (r236NativeAppendCount (traceBeforeBlock selected)
            (MoreTransitions (beginTransition (blockOpening selected)) (appendTransitions (blockBody selected) (traceAfterBlock selected)))))
          (cong transitionCount (blockDecomposition selected)))

    0 finish : {first, z : SystemState Nat ToyKey ToyValue ToyRuntime String} -> {run : Transitions first z} ->
      (selected : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 run) ->
      transitionCount (traceAfterBlock selected) = 0 ->
      {label : Action Nat ToyKey ToyValue ToyRuntime String} -> (hit : LocatedActionOccurrence label run) ->
      LTE (transitionCount (traceBeforeBlock selected) + actorBlockTransitionCount selected) (locatedActionOrdinal hit) ->
      macroRenameAction (renameForward r220NameSwap) label = label
    finish {run} selected empty = r233FixedSuffixPastEnd run
      (transitionCount (traceBeforeBlock selected) + actorBlockTransitionCount selected)
      (fullCut selected empty) (macroRenameAction (renameForward r220NameSwap))
