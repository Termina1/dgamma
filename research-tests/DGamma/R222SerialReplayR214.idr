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

||| From a literal common initial state and equal actual request words,
||| same evaluator dictionaries force equal native tags and exact endpoints.
||| Proof terms and unrelated registry quotients are not identified.
export
0 r222AlignedSameWordObservations :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, leftEnd, rightEnd : SystemState name key value world error} ->
  {left : Transitions first leftEnd} -> {right : Transitions first rightEnd} ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  macroNativeWord left = macroNativeWord right ->
  (leftEnd = rightEnd, r222NativeTaggedWord left = r222NativeTaggedWord right)
r222AlignedSameWordObservations nameEq keyEq AlignedEnd AlignedEnd _ = (Refl, Refl)
r222AlignedSameWordObservations nameEq keyEq AlignedEnd (AlignedStep _ _ _ _ _) exact =
  case exact of Refl impossible
r222AlignedSameWordObservations nameEq keyEq (AlignedStep _ _ _ _ _) AlignedEnd exact =
  case exact of Refl impossible
r222AlignedSameWordObservations {name} {key} {world} {error} {value} nameEq keyEq
  (AlignedStep {first} {middle = leftMiddle} {finalState = leftEnd} action tag le leftTail leftAligned)
  (AlignedStep {middle = rightMiddle} {finalState = rightEnd} other otherTag re rightTail rightAligned) exact =
    startWith (split exact)
  where
    0 split : {a, b : Action name key value world error} ->
      {xs, ys : List (Action name key value world error)} ->
      a :: xs = b :: ys -> (a = b, xs = ys)
    split Refl = (Refl, Refl)

    0 atCommonMiddle :
      {next : SystemState name key value world error} ->
      (remaining : Transitions next rightEnd) ->
      (remainingAligned : AlignedTransitions name key world error value nameEq keyEq remaining) ->
      (sameState : leftMiddle = next) ->
      macroNativeWord leftTail = macroNativeWord remaining ->
      (leftEnd = rightEnd, r222NativeTaggedWord leftTail = r222NativeTaggedWord remaining)
    atCommonMiddle remaining remainingAligned Refl words =
      r222AlignedSameWordObservations nameEq keyEq leftAligned remainingAligned words

    0 startWith : (action = other, macroNativeWord leftTail = macroNativeWord rightTail) ->
      (leftEnd = rightEnd, (action, tag) :: r222NativeTaggedWord leftTail =
        (other, otherTag) :: r222NativeTaggedWord rightTail)
    startWith (sameAction, tailWord) = compareWith sameAction tailWord
      (justInjective (trans (sym le)
        (trans (cong (\a => checkedApplyAction @{nameEq} @{keyEq} a first) sameAction) re)))
      where
        0 compareWith : action = other -> macroNativeWord leftTail = macroNativeWord rightTail ->
          (tag, leftMiddle) = (otherTag, rightMiddle) ->
          (leftEnd = rightEnd, (action, tag) :: r222NativeTaggedWord leftTail =
            (other, otherTag) :: r222NativeTaggedWord rightTail)
        compareWith sameAction tailWord step = case atCommonMiddle rightTail rightAligned (cong Builtin.snd step) tailWord of
          (end, tags) => (end, cong2 (::) (cong2 (,) sameAction (cong Builtin.fst step)) tags)

||| Native replay delivers its LTS alignment together with its actual word.
||| Licensing and the macro's reached block/invariant fields are separate.
public export
record MacroAlignedReplay
  (name, key, world, error : Type) (value : key -> Type)
  (nameEq : DecEq name) (keyEq : DecEq key)
  (first : SystemState name key value world error)
  (requests : List (Action name key value world error)) where
  constructor MkMacroAlignedReplay
  alignedReplayEnd : SystemState name key value world error
  alignedReplayTrace : Transitions first alignedReplayEnd
  0 alignedReplayDictionaries : AlignedTransitions name key world error value nameEq keyEq alignedReplayTrace
  0 alignedReplayExactWord : macroNativeWord alignedReplayTrace = requests

||| Build the checked spine and its alignment simultaneously. Recursion
||| consumes the requested head and uses the actual checked next state.
export
macroReplayRequestsAligned : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (first : SystemState name key value world error) ->
  (requests : List (Action name key value world error)) ->
  Maybe (MacroAlignedReplay name key world error value nameEq keyEq first requests)
macroReplayRequestsAligned nameEq keyEq first [] = Just (MkMacroAlignedReplay first NoTransitions AlignedEnd Refl)
macroReplayRequestsAligned {name} {key} {world} {error} {value} nameEq keyEq first (action :: rest) =
  observe (checkedApplyAction @{nameEq} @{keyEq} action first) Refl
  where
    observe : (observed : Maybe (RuleTag, SystemState name key value world error)) ->
      checkedApplyAction @{nameEq} @{keyEq} action first = observed ->
      Maybe (MacroAlignedReplay name key world error value nameEq keyEq first (action :: rest))
    observe Nothing _ = Nothing
    observe (Just (tag, middle)) evaluated = case macroReplayRequestsAligned nameEq keyEq middle rest of
      Nothing => Nothing
      Just (MkMacroAlignedReplay last trace dictionaries word) =>
        Just (MkMacroAlignedReplay last (MoreTransitions (Fired nameEq keyEq action tag evaluated) trace)
          (AlignedStep action tag evaluated trace dictionaries) (cong (action ::) word))

||| A result built by either aligned native route agrees with the bare
||| evaluator's endpoint when replaying the actual request word. This
||| does not identify their dependent proof terms.
export
0 macroAlignedAgreesWithBareReplay : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first : SystemState name key value world error} -> {requests : List (Action name key value world error)} ->
  (reached : MacroAlignedReplay name key world error value nameEq keyEq first requests) ->
  map (\(end ** _) => end) (macroReplayRequests nameEq keyEq first requests) = Just (alignedReplayEnd reached)
macroAlignedAgreesWithBareReplay nameEq keyEq {first} reached =
  trans (cong (\script => map (\(end ** _) => end) (macroReplayRequests nameEq keyEq first script))
    (sym (alignedReplayExactWord reached)))
    (r222ReplayAlignedComplete nameEq keyEq (alignedReplayTrace reached) (alignedReplayDictionaries reached))

||| Replay the word of an independently aligned native trace with the same
||| dictionaries. Observation of the actual result settles its reached state.
export
0 r222AlignedInterpreterReaches :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, end : SystemState name key value world error} -> (trace : Transitions first end) ->
  AlignedTransitions name key world error value nameEq keyEq trace ->
  map alignedReplayEnd (macroReplayRequestsAligned nameEq keyEq first (macroNativeWord trace)) = Just end
r222AlignedInterpreterReaches nameEq keyEq NoTransitions AlignedEnd = Refl
r222AlignedInterpreterReaches {name} {key} {world} {error} {value} nameEq keyEq _
  (AlignedStep {first} {middle} {finalState} action tag equation tail aligned) =
  observe (macroReplayRequestsAligned nameEq keyEq middle (macroNativeWord tail)) Refl
    (r222AlignedInterpreterReaches nameEq keyEq tail aligned)
  where
    0 observe :
      (observed : Maybe (MacroAlignedReplay name key world error value nameEq keyEq middle (macroNativeWord tail))) ->
      (exact : macroReplayRequestsAligned nameEq keyEq middle (macroNativeWord tail) = observed) ->
      map alignedReplayEnd observed = Just finalState ->
      map alignedReplayEnd (macroReplayRequestsAligned nameEq keyEq first (action :: macroNativeWord tail)) = Just finalState
    observe Nothing exact success = case success of Refl impossible
    observe (Just (MkMacroAlignedReplay last trace dictionaries word)) exact success =
      rewrite equation in rewrite exact in success

||| The stronger trace-producing interpreter succeeds on requests derived
||| from the same original physical blocks. The actual result therefore carries
||| dictionary alignment and the exact request word at the real BA endpoint;
||| no alternate fixture, equality of trace proofs, or global license is claimed.
export
0 r222R214AlignedReplayEnd :
  map alignedReplayEnd (macroReplayRequestsAligned
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (r213PairCut 0)
    (macroNativeWord (traceBeforeBlock r213PairLeftBlock) ++
     map (macroRenameAction (renameForward r220NameSwap)) (macroNativeWord (actorBlockTrace r213PairRightBlock)) ++
     map (macroRenameAction (renameForward r220NameSwap)) (macroNativeWord (actorBlockTrace r213PairLeftBlock)) ++
     macroNativeWord (traceAfterBlock r213PairRightBlock))) = Just (fst r220BAPlan)
r222R214AlignedReplayEnd =
  trans (cong (\script => map alignedReplayEnd (macroReplayRequestsAligned
    (the (DecEq Nat) %search) (the (DecEq ToyKey) %search) (r213PairCut 0) script))
    (sym r222R214ReplayedWord))
    (r222AlignedInterpreterReaches (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
      (licensedTrace (snd r220BAPlan)) (licensedAlignment (snd r220BAPlan)))
