module DGamma.R231Cut16Geometry

import DGamma.Core
import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R222MacroAdjacentLayout
import DGamma.R222MacroEndpoint
import DGamma.R222MacroOccurrence
import DGamma.R222R221NominalIntegration
import DGamma.R231AdjacentOccupied
import DGamma.R231Cut16Body
import DGamma.R231Cut16Sanction
import DGamma.R231Cut16Sites
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Derive both reached starts from the original selected left start,
||| equal right width, and native zero-gap order of the returned blocks.
public export
0 cut16ReachedBandStarts :
  {finished : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {reached : Transitions (r213PairCut 0) finished} ->
  {reachedRight : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 reached} ->
  {reachedLeft : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 reached} ->
  {pi : NameBijection Nat} ->
  (layout : MacroAdjacentLayout Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (decomposedBlock cut16NominalDecomposition 4 (safetyLeftInOrder cut16Safety))
    (decomposedBlock cut16NominalDecomposition 0 (safetyRightInOrder cut16Safety))
    reachedRight reachedLeft pi) ->
  (transitionCount (traceBeforeBlock reachedRight) = 2,
   transitionCount (traceBeforeBlock reachedLeft) = 8)
cut16ReachedBandStarts {reachedRight} {reachedLeft} layout =
  (sym (equalPrefixLength layout),
   trans (macroNativeAdjacentCut reachedRight reachedLeft (reachedSelectedOrder layout) (reachedNoGap layout))
     (cong2 (+) (sym (equalPrefixLength layout)) (sym (rightInclusiveWidth layout))))

||| The slab offsets 5, 0, and 1 are forced by the actual layout laws;
||| nothing fixes the implementation of the returned coordinate bijection.
public export
0 cut16ReachedCoordinates :
  {finished : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {reached : Transitions (r213PairCut 0) finished} ->
  {reachedRight : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 reached} ->
  {reachedLeft : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 reached} ->
  {pi : NameBijection Nat} ->
  (layout : MacroAdjacentLayout Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (decomposedBlock cut16NominalDecomposition 4 (safetyLeftInOrder cut16Safety))
    (decomposedBlock cut16NominalDecomposition 0 (safetyRightInOrder cut16Safety))
    reachedRight reachedLeft pi) ->
  (renameForward pi 15 = 7, renameForward pi 2 = 8, renameForward pi 3 = 9)
cut16ReachedCoordinates {finished} {reached} {reachedRight} {reachedLeft} {pi} layout =
  forwardOffsets layout Refl Refl Refl Refl (cut16ReachedBandStarts {finished} {reached} {reachedRight} {reachedLeft} {pi} layout)
  where
    0 forwardOffsets :
      {sourceLeft : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
        (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 (licensedTrace r213PairPlan)} ->
      {sourceRight : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
        (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 (licensedTrace r213PairPlan)} ->
      MacroAdjacentLayout Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
        sourceLeft sourceRight reachedRight reachedLeft pi ->
      transitionCount (traceBeforeBlock sourceLeft) = 2 -> transitionCount (traceBeforeBlock sourceRight) = 10 ->
      actorBlockTransitionCount sourceLeft = 8 -> actorBlockTransitionCount sourceRight = 6 ->
      (transitionCount (traceBeforeBlock reachedRight) = 2, transitionCount (traceBeforeBlock reachedLeft) = 8) ->
      (renameForward pi 15 = 7, renameForward pi 2 = 8, renameForward pi 3 = 9)
    forwardOffsets layout leftStart rightStart leftWidth rightWidth (rightAt, leftAt) =
      (trans (cong (renameForward pi) (sym (cong (+ 5) rightStart)))
        (trans (forwardRightInterval layout 5 (replace {p = LT 5} (sym rightWidth)
          (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc (LTESucc LTEZero))))))))
          (cong (+ 5) rightAt)),
       trans (cong (renameForward pi) (sym (cong (+ 0) leftStart)))
        (trans (forwardLeftInterval layout 0 (replace {p = LT 0} (sym leftWidth) (LTESucc LTEZero)))
          (cong (+ 0) leftAt)),
       trans (cong (renameForward pi) (sym (cong (+ 1) leftStart)))
        (trans (forwardLeftInterval layout 1 (replace {p = LT 1} (sym leftWidth) (LTESucc (LTESucc LTEZero))))
          (cong (+ 1) leftAt)))

||| The exact selected cut16 layout cannot coexist with native aligned
||| transport for ANY reached trace and ANY names/positions bijections.
||| No endpoint or external word assumption is needed for this implication.
public export
0 cut16LayoutKernelImpossible :
  {finished : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
  {reached : Transitions (r213PairCut 0) finished} ->
  {reachedRight : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 0 reached} ->
  {reachedLeft : LocatedOpenEpisodeBlock Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) 4 reached} ->
  (rho, pi : NameBijection Nat) ->
  (bundle : ReplayInvariantBundle Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) reached) ->
  (kernel : MacroBoundaryKernel Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) rho pi (licensedTrace r213PairPlan) reached) ->
  (layout : MacroAdjacentLayout Nat ToyKey ToyRuntime String ToyValue
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    (decomposedBlock cut16NominalDecomposition 4 (safetyLeftInOrder cut16Safety))
    (decomposedBlock cut16NominalDecomposition 0 (safetyRightInOrder cut16Safety))
    reachedRight reachedLeft pi) ->
  Void
cut16LayoutKernelImpossible {finished} {reached} {reachedRight} {reachedLeft} rho pi bundle kernel layout =
  fromSites (licensedTrace r213PairPlan) (replayAligned bundle) (macroEdgeOccurrences kernel)
    cut16SourceRoot cut16SourceBegin cut16SourceChild
    (cut16ReachedCoordinates {finished} {reached} {reachedRight} {reachedLeft} {pi} layout)
  where
    0 fromSites : {sourceEnd : SystemState Nat ToyKey ToyValue ToyRuntime String} ->
      (source : Transitions (r213PairCut 0) sourceEnd) ->
      AlignedTransitions Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) reached ->
      MacroOccurrenceTransport Nat ToyKey ToyRuntime String ToyValue rho pi source reached ->
      (hit : LocatedActionOccurrence (OInsert 2 Root providerComponent) source ** locatedActionOrdinal hit = 15) ->
      (hit : LocatedActionOccurrence (LBegin 4) source ** locatedActionOrdinal hit = 2) ->
      (hit : LocatedActionOccurrence (OInsert 5 (ChildOf 4) providerComponent) source ** locatedActionOrdinal hit = 3) ->
      (renameForward pi 15 = 7, renameForward pi 2 = 8, renameForward pi 3 = 9) -> Void
    fromSites source aligned transported (rootHit ** rootIndex) (beginHit ** beginIndex) (childHit ** childIndex)
        (rootAt, beginAt, childAt) =
      macroImagesRootBeginChildImpossible (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
        2 4 5 4 providerComponent providerComponent cut16ProviderOverlap
        source reached aligned rho pi transported rootHit beginHit childHit 7
        (trans (cong (renameForward pi) rootIndex) rootAt)
        (trans (cong (renameForward pi) beginIndex) beginAt)
        (trans (cong (renameForward pi) childIndex) childAt)
