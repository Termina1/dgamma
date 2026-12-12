module DGamma.R234RepairedMacro

import DGamma.Calculus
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
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R221BABlockFields
import DGamma.R221BAInvariantFinal
import DGamma.R222MacroAdjacentLayout
import DGamma.R222MacroEndpoint
import DGamma.R222MacroOccurrence
import DGamma.R223ReturnedReplay
import DGamma.R230LegacyNominalProducer
import DGamma.R232RepairedCut
import DGamma.R233PairSelection
import DGamma.R233RepairedLayout
import DGamma.R233RepairEvidence
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Pack a two-member reached result using the physically ordered inputs.
||| The selected members reduce to these windows, not to independent witnesses.
export
0 r234PackTwoWindows :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  (protocol : RegistrationProtocol key value world error) ->
  (left, right : name) -> (different : Not (left = right)) ->
  {initial, sourceFinal, reachedFinal : SystemState name key value world error} ->
  (original : Transitions initial sourceFinal) ->
  (sourceBlocks : ActorBlockDecomposition name key world error value nameEq keyEq [left,right] original) ->
  (sourceBundle : ReplayInvariantBundle name key world error value protocol nameEq keyEq original) ->
  (safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq
    (MkAdjacentActorOrderSwap [] left right [] Refl Refl different) original sourceBlocks sourceBundle) ->
  (reached : Transitions initial reachedFinal) ->
  (early : LocatedOpenEpisodeBlock name key world error value nameEq keyEq right reached) ->
  (late : LocatedOpenEpisodeBlock name key world error value nameEq keyEq left reached) ->
  (ordered : BlockBefore name key world error value nameEq keyEq reached right left early late) ->
  (covered : LifecycleActorsCovered [right,left] reached) ->
  (rho : NameBijection name) -> (pi : NameBijection Nat) ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq reached ->
  MacroBoundaryKernel name key world error value nameEq keyEq rho pi original reached ->
  MacroAdjacentLayout name key world error value nameEq keyEq
    (decomposedBlock sourceBlocks left (safetyLeftInOrder safe))
    (decomposedBlock sourceBlocks right (safetyRightInOrder safe)) early late pi ->
  ((selected : name) -> (fiber : Fiber name key value world error) ->
    lookupFiber @{nameEq} selected (registry initial) = Just fiber -> renameForward rho selected = selected) ->
  ((selected : name) -> Not (renameForward rho selected = selected) ->
    (parent : Parent name ** component : Component key value world error **
      Either
        (LocatedActionOccurrence (OInsert selected parent component)
          (blockBody (decomposedBlock sourceBlocks left (safetyLeftInOrder safe))))
        (LocatedActionOccurrence (OInsert selected parent component)
          (blockBody (decomposedBlock sourceBlocks right (safetyRightInOrder safe)))))) ->
  ({a : Action name key value world error} -> (hit : LocatedActionOccurrence a original) ->
    LTE (transitionCount (traceBeforeBlock (decomposedBlock sourceBlocks right (safetyRightInOrder safe))) +
         actorBlockTransitionCount (decomposedBlock sourceBlocks right (safetyRightInOrder safe))) (locatedActionOrdinal hit) ->
    macroRenameAction (renameForward rho) a = a) ->
  ({a : Action name key value world error} -> (hit : LocatedActionOccurrence a reached) ->
    LTE (transitionCount (traceBeforeBlock late) + actorBlockTransitionCount late) (locatedActionOrdinal hit) ->
    macroRenameAction (renameBackward rho) a = a) ->
  legacyNominalMacroResult nameEq keyEq protocol
    (MkAdjacentActorOrderSwap [] left right [] Refl Refl different) original sourceBlocks sourceBundle safe
r234PackTwoWindows nameEq keyEq protocol left right different {reachedFinal}
    original sourceBlocks sourceBundle safe reached early late ordered covered rho pi bundle kernel layout
    initialFixed births originalSuffix reachedSuffix =
  (reachedFinal ** reached ** r233TwoBlockDecomposition reached early late
    (\same => different (sym same)) ordered covered ** Here ** There Here ** rho ** pi **
    (bundle, kernel, layout, initialFixed, births, originalSuffix, reachedSuffix))

||| A finite nonlegacy return on the original licensed run with R232's
||| repaired selector. The reached run is the certified BA reference.
export
0 r234RepairedMacroReturn :
  legacyNominalMacroResult (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    r174ProvisionProtocol r213PairSwap (licensedTrace r213PairPlan)
    repairedCutDecomposition r214bPairBundle repairedCutSafety
r234RepairedMacroReturn = r234PackTwoWindows (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  r174ProvisionProtocol 4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan)
  repairedCutDecomposition r214bPairBundle repairedCutSafety
  (licensedTrace (DPair.snd r220BAPlan)) r221BABlock0 r221BABlock4
  (DPair.fst r233BAAdjacent) r221BALifecycleCoverage r220NameSwap r220PositionSwap
  r221BAReplayInvariantBundle r223R214ReferenceBoundary r233RepairedLayout
  (Builtin.fst r233RepairedNameSupport) (Builtin.snd r233RepairedNameSupport)
  (\hit, bound => (Builtin.fst r233FixedSuffixes) hit bound)
  (\hit, bound => (Builtin.snd r233FixedSuffixes) hit bound)

||| Read an actual typed retire image and endpoint quietness from the
||| same dependent return. The image retains its renamed label, physical
||| coordinate and rule tag, not a separately supplied BA occurrence.
export
0 r234ReadReturnedRetire :
  (final : SystemState Nat ToyKey ToyValue ToyRuntime String **
    run : Transitions (r213PairCut 0) final ** rho : NameBijection Nat ** pi : NameBijection Nat **
    retired : LocatedActionOccurrence (ORetire 2) (licensedTrace r213PairPlan) **
    (MacroImage Nat ToyKey ToyRuntime String ToyValue (renameForward rho) (renameForward pi)
      {source = licensedTrace r213PairPlan} {target = run} retired,
     quiet @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} final = True))
r234ReadReturnedRetire = readResult r213PairSwap (licensedTrace r213PairPlan)
  repairedCutDecomposition r214bPairBundle repairedCutSafety r234RepairedMacroReturn
  (DPair.fst (Builtin.fst r233SourceDisposal))
  where
    0 readResult :
      {initial, sourceFinal : SystemState Nat ToyKey ToyValue ToyRuntime String} -> {before, after : List Nat} ->
      (swap : AdjacentActorOrderSwap Nat before after) -> (original : Transitions initial sourceFinal) ->
      (sourceBlocks : ActorBlockDecomposition Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search)
        (the (DecEq ToyKey) %search) before original) ->
      (sourceBundle : ReplayInvariantBundle Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
        (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) original) ->
      (safe : AdjacentActorSwapSafety Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
        (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) swap original sourceBlocks sourceBundle) ->
      legacyNominalMacroResult (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
        r174ProvisionProtocol swap original sourceBlocks sourceBundle safe ->
      LocatedActionOccurrence (ORetire 2) original ->
      (final : SystemState Nat ToyKey ToyValue ToyRuntime String **
        run : Transitions initial final ** rho : NameBijection Nat ** pi : NameBijection Nat **
        retired : LocatedActionOccurrence (ORetire 2) original **
        (MacroImage Nat ToyKey ToyRuntime String ToyValue (renameForward rho) (renameForward pi)
          {source = original} {target = run} retired,
         quiet @{the (DecEq Nat) %search} @{the (DecEq ToyKey) %search} final = True))
    readResult swap original sourceBlocks sourceBundle safe
      (final ** run ** _ ** _ ** _ ** rho ** pi ** (bundle, kernel, _, _, _, _, _)) retired =
        (final ** run ** rho ** pi ** retired **
          (toMacroRight (macroEdgeOccurrences kernel) retired, replayQuiet bundle))
