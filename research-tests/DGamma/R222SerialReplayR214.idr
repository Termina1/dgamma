module DGamma.R222SerialReplayR214

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19SurfaceSpike
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionBlocks
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import DGamma.R220BATrajectory
import DGamma.R222SerialCheckedReplay
import DGamma.R222MacroOccurrence
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Re-run the checked steps from the same existing source; no BA state,
||| trajectory or desired result is passed to the interpreter. Only the
||| already approved supported name map is reused from R220.
export
0 r222SerialR214Returned : Maybe (end : SystemState Nat ToyKey ToyValue ToyRuntime String **
  Transitions (r213PairCut 0) end)
r222SerialR214Returned = case macroReplaySelectedRequests
  (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  r213PairLeftBlock r213PairRightBlock (safetyBlocksOrdered r214bPairSafety)
  (safetyBlocksAdjacent r214bPairSafety) r220NameSwap of
    Nothing => Nothing
    Just (end ** (trace ** word)) => Just (end ** trace)

||| Replaying a native aligned trace's own word returns its actual endpoint.
||| We compare observations, not the proof terms inside a Fired transition.
export
0 r222ReplayAlignedComplete :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, end : SystemState name key value world error} ->
  (trace : Transitions first end) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  map (\(last ** _) => last) (macroReplayRequests nameEq keyEq first (macroNativeWord trace)) = Just end
r222ReplayAlignedComplete nameEq keyEq NoTransitions AlignedEnd = Refl
r222ReplayAlignedComplete {name} {key} {world} {error} {value} nameEq keyEq _
  (AlignedStep {first} {middle} {finalState} action tag equation tail aligned) =
  observe (macroReplayRequests nameEq keyEq middle (macroNativeWord tail)) Refl
    (r222ReplayAlignedComplete nameEq keyEq tail aligned)
  where
    0 observe :
      (observed : Maybe (last : SystemState name key value world error **
        part : Transitions middle last ** macroNativeWord part = macroNativeWord tail)) ->
      (exact : macroReplayRequests nameEq keyEq middle (macroNativeWord tail) = observed) ->
      map (\(last ** _) => last) observed = Just finalState ->
      map (\(last ** _) => last) (macroReplayRequests nameEq keyEq first
        (action :: macroNativeWord tail)) = Just finalState
    observe Nothing exact ends = case ends of Refl impossible
    observe (Just (last ** (part ** word))) exact ends = rewrite equation in rewrite exact in ends

||| Only the actual action word is compared here. The certified native BA
||| gives the evaluator success later, without matching executor proof terms.
export
0 r222R214ReplayedWord :
  macroNativeWord (licensedTrace (snd r220BAPlan)) =
    (macroNativeWord (traceBeforeBlock r213PairLeftBlock) ++
     map (macroRenameAction (renameForward r220NameSwap)) (macroNativeWord (actorBlockTrace r213PairRightBlock)) ++
     map (macroRenameAction (renameForward r220NameSwap)) (macroNativeWord (actorBlockTrace r213PairLeftBlock)) ++
     macroNativeWord (traceAfterBlock r213PairRightBlock))
r222R214ReplayedWord = Refl

||| The evaluator actually called on source-derived BA requests reaches
||| the exact independently checked BA endpoint. No equality of dependent
||| transition proof terms is needed, and no reached input is fed to replay.
export
0 r222R214ReplayEnd :
  map (\(end ** _) => end) (macroReplaySelectedRequests
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    r213PairLeftBlock r213PairRightBlock (safetyBlocksOrdered r214bPairSafety)
    (safetyBlocksAdjacent r214bPairSafety) r220NameSwap) = Just (fst r220BAPlan)
r222R214ReplayEnd =
  trans (cong (\actions => map (\(end ** _) => end) (macroReplayRequests
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (r213PairCut 0) actions))
    (sym r222R214ReplayedWord))
    (r222ReplayAlignedComplete (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
      (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan)))

||| Native observation: every position contains its actual action and tag.
export
0 r222NativeTaggedWord : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, end : SystemState name key value world error} -> Transitions first end ->
  List (Action name key value world error, RuleTag)
r222NativeTaggedWord NoTransitions = []
r222NativeTaggedWord (MoreTransitions (Fired _ _ action tag _) rest) =
  (action, tag) :: r222NativeTaggedWord rest
