module DGamma.R236PickedMacroReturn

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
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R220BATrajectory
import DGamma.R221BABlockShape
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.R221BABlockFields
import DGamma.R221PairReadSupport
import DGamma.R221BAInvariantFinal
import DGamma.R222MacroAdjacentLayout
import DGamma.R222MacroEndpoint
import DGamma.R222MacroOccurrence
import DGamma.R223ReturnedReplay
import DGamma.R230LegacyNominalProducer
import DGamma.R231Cut16Sanction
import DGamma.R232ForcedTailExtension
import DGamma.R233RepairEvidence
import DGamma.R233RepairedLayout
import DGamma.R234OriginalDisposal
import DGamma.R234RepairedMacro
import DGamma.R236Clip16Safety
import DGamma.R236PickedMacroGeometry
import DGamma.R236PickedBirthSupport
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Complete macro return at the safety-selected promoted members. The
||| reached trace is the certified R221 reference BA, not interpreter output.
export
0 r236MacroOfPicked : (picked : R236Clip16Pick) ->
  (safe : AdjacentActorSwapSafety Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r213PairSwap
    (licensedTrace r213PairPlan) (reselected picked) r214bPairBundle) ->
  legacyNominalMacroResult (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r174ProvisionProtocol
    r213PairSwap (licensedTrace r213PairPlan) (reselected picked) r214bPairBundle safe
r236MacroOfPicked picked safe =
  r234PackTwoWindows (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r174ProvisionProtocol
    4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan) (reselected picked) r214bPairBundle safe
    (licensedTrace (DPair.snd r220BAPlan)) r221BABlock0 r221BABlock4
    (DPair.fst r233BAAdjacent) r221BALifecycleCoverage r220NameSwap r220PositionSwap
    r221BAReplayInvariantBundle r223R214ReferenceBoundary
    (r236PickedLayoutAtMembers picked (safetyLeftInOrder safe) (safetyRightInOrder safe))
    (Builtin.fst r221BoundaryNameSupport)
    (r236PickedMovedBirths picked (safetyLeftInOrder safe) (safetyRightInOrder safe))
    (\hit, bound => r236PickedForwardSuffix picked (safetyRightInOrder safe) hit bound)
    (\hit, bound => Builtin.snd r233FixedSuffixes hit bound)

||| One dependent result ties the original checker's exact Just equation,
||| the new nomination's actual safety, and the complete finite BA macro.
||| No macro at the unmodified cut-16 width is being asserted.
export
0 r236Clip16Macro :
  (picked : R236Clip16Pick **
   origin : (r234ReselectOriginalPair (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
       4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan) cut16NominalDecomposition
       (licensedAlignment r213PairPlan) = Just picked) **
   safe : AdjacentActorSwapSafety Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
     (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r213PairSwap
     (licensedTrace r213PairPlan) (reselected picked) r214bPairBundle **
   legacyNominalMacroResult (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r174ProvisionProtocol
     r213PairSwap (licensedTrace r213PairPlan) (reselected picked) r214bPairBundle safe)
r236Clip16Macro = attach
  (\picked => r234ReselectOriginalPair (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
     4 0 (actorDistinct r213PairSwap) (licensedTrace r213PairPlan) cut16NominalDecomposition
     (licensedAlignment r213PairPlan) = Just picked)
  (\picked => AdjacentActorSwapSafety Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r213PairSwap
    (licensedTrace r213PairPlan) (reselected picked) r214bPairBundle)
  (\picked, safe => legacyNominalMacroResult (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) r174ProvisionProtocol
    r213PairSwap (licensedTrace r213PairPlan) (reselected picked) r214bPairBundle safe)
  r236MacroOfPicked r236Clip16SafeSelection
  where
    0 attach : {pick : Type} -> (Origin : pick -> Type) -> (Safe : pick -> Type) ->
      (Result : (picked : pick) -> Safe picked -> Type) ->
      ((picked : pick) -> (safe : Safe picked) -> Result picked safe) ->
      (picked : pick ** (Origin picked, Safe picked)) ->
      (picked : pick ** fact : Origin picked ** safe : Safe picked ** Result picked safe)
    attach origin safe result finish (picked ** (actual, sanctioned)) =
      (picked ** actual ** sanctioned ** finish picked sanctioned)
