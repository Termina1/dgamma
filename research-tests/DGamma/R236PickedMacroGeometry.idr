module DGamma.R236PickedMacroGeometry

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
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
import DGamma.R222MacroAdjacentLayout
import DGamma.R231Cut16Body
import DGamma.R231Cut16Sanction
import DGamma.R232ForcedTailExtension
import DGamma.R233PairSelection
import DGamma.R233WindowGeometry
import DGamma.R233RepairedLayout
import DGamma.R234OriginalDisposal
import DGamma.R236OpeningGeometry
import DGamma.R236ReselectedSafety
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The result type of recognition at the original licensed clip-16 input.
||| Not a new selector, record field, or claim that this result is inhabited.
public export
0 R236Clip16Pick : Type
R236Clip16Pick = OriginalPairReselection Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
  (the (DecEq ToyKey) %search) 4 0 (licensedTrace r213PairPlan) cut16NominalDecomposition

||| Read the actual promoted member bands. The cross-run prefix equation
||| uses the certified literal AB/BA prefix, not equality from cut lengths.
export
0 r236PickedBands : (picked : R236Clip16Pick) ->
  (the (cut : SystemState Nat ToyKey ToyValue ToyRuntime String ** Transitions (r213PairCut 0) cut)
     (blockPreStart (decomposedBlock (reselected picked) 4 Here) ** traceBeforeBlock (decomposedBlock (reselected picked) 4 Here)) =
     (blockPreStart r221BABlock0 ** traceBeforeBlock r221BABlock0),
   (transitionCount (traceBeforeBlock (decomposedBlock (reselected picked) 4 Here)) = 2,
    actorBlockTransitionCount (decomposedBlock (reselected picked) 4 Here) = 8),
   (transitionCount (traceBeforeBlock (decomposedBlock (reselected picked) 0 (There Here))) = 10,
    actorBlockTransitionCount (decomposedBlock (reselected picked) 0 (There Here)) = 8),
   transitionCount (traceAfterBlock (decomposedBlock (reselected picked) 0 (There Here))) = 0)
r236PickedBands picked = attach
  (decomposedBlock (reselected picked) 4 Here) (decomposedBlock (reselected picked) 0 (There Here))
  r213PairLeftBlock cut16RightBlock r221BABlock0 (r236DisposalLeftGeometry picked) r233SharedOpeningPrefix r233SourceLeftCuts
  (r236SameOpeningCount (decomposedBlock (reselected picked) 0 (There Here)) cut16RightBlock)
  (advancedWidth picked) (advancedSuffix picked)
  (Builtin.fst cut16RightBoundary, Builtin.fst (Builtin.snd cut16RightBoundary), Builtin.fst (Builtin.snd (Builtin.snd cut16RightBoundary)))
  where
    0 attach : {first, z, y : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      {source : Transitions first z} -> {reached : Transitions first y} ->
      (abLeft : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 source) ->
      (abRight : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 source) ->
      (priorLeft : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 source) ->
      (priorRight : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 source) ->
      (baRight : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 reached) ->
      (the (cut : SystemState Nat ToyKey ToyValue ToyRuntime String ** Transitions first cut)
         (blockPreStart abLeft ** traceBeforeBlock abLeft) = (blockPreStart priorLeft ** traceBeforeBlock priorLeft),
       the (s : SystemState Nat ToyKey ToyValue ToyRuntime String ** t : SystemState Nat ToyKey ToyValue ToyRuntime String ** Transitions s t)
         (blockStart abLeft ** blockEnd abLeft ** blockBody abLeft) = (blockStart priorLeft ** blockEnd priorLeft ** blockBody priorLeft)) ->
      (the (cut : SystemState Nat ToyKey ToyValue ToyRuntime String ** Transitions first cut)
         (blockPreStart priorLeft ** traceBeforeBlock priorLeft) = (blockPreStart baRight ** traceBeforeBlock baRight)) ->
      (transitionCount (traceBeforeBlock priorLeft) = 2, actorBlockTransitionCount priorLeft = 8) ->
      transitionCount (traceBeforeBlock abRight) = transitionCount (traceBeforeBlock priorRight) ->
      actorBlockTransitionCount abRight = actorBlockTransitionCount priorRight + 2 ->
      transitionCount (traceAfterBlock priorRight) = S (S (transitionCount (traceAfterBlock abRight))) ->
      (transitionCount (traceBeforeBlock priorRight) = 10, actorBlockTransitionCount priorRight = 6,
       transitionCount (traceAfterBlock priorRight) = 2) ->
      (the (cut : SystemState Nat ToyKey ToyValue ToyRuntime String ** Transitions first cut)
         (blockPreStart abLeft ** traceBeforeBlock abLeft) = (blockPreStart baRight ** traceBeforeBlock baRight),
       (transitionCount (traceBeforeBlock abLeft) = 2, actorBlockTransitionCount abLeft = 8),
       (transitionCount (traceBeforeBlock abRight) = 10, actorBlockTransitionCount abRight = 8),
       transitionCount (traceAfterBlock abRight) = 0)
    attach abLeft abRight priorLeft priorRight baRight (pre, body) shared (leftCut, leftWidth) rightCut grew shrank (rightStart, rightWidth, oldTail) =
      (trans pre shared,
       (trans (cong (\slice => transitionCount (DPair.snd slice)) pre) leftCut,
        trans (cong (\slice => S (transitionCount (DPair.snd (DPair.snd slice)))) body) leftWidth),
       (trans rightCut rightStart, trans grew (cong (+ 2) rightWidth)),
       successorEqualityInjective (successorEqualityInjective (trans (sym shrank) oldTail)))

||| Entire physical layout at the canonical *reselected* members and the
||| two literal windows of the certified BA reference run.
export
0 r236PickedLayoutCanonical : (picked : R236Clip16Pick) ->
  MacroAdjacentLayout Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (decomposedBlock (reselected picked) 4 Here) (decomposedBlock (reselected picked) 0 (There Here))
    r221BABlock0 r221BABlock4 r220PositionSwap
r236PickedLayoutCanonical picked = assemble
  (decomposedBlock (reselected picked) 4 Here) (decomposedBlock (reselected picked) 0 (There Here))
  r221BABlock0 r221BABlock4 (reselectedOrder picked) (DPair.fst r233BAAdjacent)
  (trans (unchangedGap picked) (safetyBlocksAdjacent cut16Safety)) (DPair.snd r233BAAdjacent)
  (r236PickedBands picked) r221BABlockPositions r233ReachedLeftSuffix
  where
    0 assemble : {first, z, y : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      {source : Transitions first z} -> {reached : Transitions first y} ->
      (abLeft : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 source) ->
      (abRight : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 source) ->
      (baRight : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 reached) ->
      (baLeft : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 reached) ->
      (ab : BlockBefore Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) source 4 0 abLeft abRight) ->
      (ba : BlockBefore Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) reached 0 4 baRight baLeft) ->
      transitionCount (betweenBlocks ab) = 0 -> transitionCount (betweenBlocks ba) = 0 ->
      (the (cut : SystemState Nat ToyKey ToyValue ToyRuntime String ** Transitions first cut)
         (blockPreStart abLeft ** traceBeforeBlock abLeft) = (blockPreStart baRight ** traceBeforeBlock baRight),
       (transitionCount (traceBeforeBlock abLeft) = 2, actorBlockTransitionCount abLeft = 8),
       (transitionCount (traceBeforeBlock abRight) = 10, actorBlockTransitionCount abRight = 8),
       transitionCount (traceAfterBlock abRight) = 0) ->
      (transitionCount (traceBeforeBlock baRight) = 2, transitionCount (blockBody baRight) = 7,
       transitionCount (traceBeforeBlock baLeft) = 10, transitionCount (blockBody baLeft) = 7) ->
      transitionCount (traceAfterBlock baLeft) = 0 ->
      MacroAdjacentLayout Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
        abLeft abRight baRight baLeft r220PositionSwap
    assemble abLeft abRight baRight baLeft ab ba abGap baGap (shared, abLeftBand, (rightCut, rightWidth), abTail)
      (baRightCut, baRightBody, baLeftCut, baLeftBody) baTail =
        r233LayoutFromCuts abLeft abRight baRight baLeft ab ba abGap baGap shared abLeftBand
          (baLeftCut, cong S baLeftBody) (rightCut, rightWidth) (trans abTail (sym baTail))
          (trans rightWidth (sym (cong S baRightBody)),
           \k, bound => trans (cong (\start => renameForward r220PositionSwap (start + k)) rightCut)
             (trans (Builtin.snd (Builtin.fst r220PositionLaw k (replace {p = LT k} rightWidth bound)))
               (cong (+ k) (sym baRightCut))))

||| Reindex the layout by the two roster members used by the consumer,
||| not by identifying independent block decomposition proof values.
export
0 r236PickedLayoutAtMembers : (picked : R236Clip16Pick) -> (lm : Elem (the Nat 4) [4,0]) -> (rm : Elem (the Nat 0) [4,0]) ->
  MacroAdjacentLayout Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (decomposedBlock (reselected picked) 4 lm) (decomposedBlock (reselected picked) 0 rm) r221BABlock0 r221BABlock4 r220PositionSwap
r236PickedLayoutAtMembers picked lm rm = carry
  (\le, ri => MacroAdjacentLayout Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (decomposedBlock (reselected picked) 4 le) (decomposedBlock (reselected picked) 0 ri) r221BABlock0 r221BABlock4 r220PositionSwap)
  (r236PickedLayoutCanonical picked) lm rm
  (Builtin.fst (r233PairMemberCanonical (actorDistinct r213PairSwap)) lm)
  (Builtin.snd (r233PairMemberCanonical (actorDistinct r213PairSwap)) rm)
  where
    0 carry : (rel : Elem (the Nat 4) [4,0] -> Elem (the Nat 0) [4,0] -> Type) ->
      rel Here (There Here) -> (le : Elem 4 [4,0]) -> (ri : Elem 0 [4,0]) ->
      le = Here -> ri = There Here -> rel le ri
    carry rel actual _ _ Refl Refl = actual
