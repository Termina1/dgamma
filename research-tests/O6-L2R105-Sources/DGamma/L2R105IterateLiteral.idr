module DGamma.L2R105IterateLiteral

import Data.DPair
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut
import DGamma.L2R75NativeRequests
import DGamma.L2R93EmptyChildPayload
import DGamma.L2R93PacketEdgeDictionaries
import DGamma.L2R93PacketSlot
import DGamma.L2R93PacketSpineFailure
import DGamma.L2R100OriginalSuffixGrammar
import DGamma.L2R100OriginalSuffixRefusal
import DGamma.L2R100RelocatedTape
import DGamma.L2R101CursorControls
import DGamma.L2R101LiteralRankedRelocation
import DGamma.L2R103NativeEdgeAt
import DGamma.L2R103IsRootInsert
import DGamma.L2R103RootBirthAt
import DGamma.L2R103FiveBeforeBirth
import DGamma.L2R103OriginalGuardRefusal
import DGamma.L2R103OriginalGuardsPassed
import DGamma.L2R103CandidateExecution
import DGamma.L2R103PhysicalDiscoveryResult
import DGamma.L2R105AdvanceBound
import DGamma.L2R105AdvanceInput
import DGamma.L2R105DiscoveryInput
import DGamma.L2R105RejectedDiscovery
import DGamma.L2R105RestrictedIteration
import DGamma.L2R105RootSlotInside
import DGamma.L2R105RunInput
import DGamma.L2R105SuccessAsResult
import DGamma.L2R105TrialSuccess

%default total
%unbound_implicits off

||| Try exactly one R103 result per reached input. A zero remaining
||| budget still observes the real trial; its success is impossible by
||| the checked count bound. There is no separate fuel-stop constructor.
export
iterateLiteral : (ne : DecEq Nat) -> (ke : DecEq Bool) -> (budget : Nat) ->
  {0 initialName : DecEq Nat} -> {0 initialKey : DecEq Bool} ->
  {0 initial : SystemState Nat Bool (\_ => Unit) Unit String} -> (request : DiscoveryInput initialName initialKey initial) ->
  (0 bound : LTE (transitionCount (inputTape request)) (inputSlot request + budget)) ->
  (terminal : DiscoveryInput initialName initialKey initial **
    (successes : Nat ** RestrictedIteration ne ke request terminal successes))
iterateLiteral ne ke budget request bound = consume budget bound (runInput ne ke request) Refl
  where
    finish : (answer : PhysicalDiscoveryResult ne ke (inputTape request) (inputSlot request)) ->
      (0 rejected : RejectedDiscovery answer) -> (0 literal : runInput ne ke request = answer) ->
      (terminal : DiscoveryInput initialName initialKey initial **
        (successes : Nat ** RestrictedIteration ne ke request terminal successes))
    finish answer rejected literal = (request ** (0 ** IterationStopped answer rejected literal))

    extend : (remaining : Nat) -> (success : TrialSuccess ne ke (inputTape request) (inputSlot request)) ->
      (0 hereBound : LTE (transitionCount (inputTape request)) (inputSlot request + S remaining)) ->
      (0 literal : runInput ne ke request = successAsResult (inputTape request) success) ->
      (terminal : DiscoveryInput initialName initialKey initial **
        (successes : Nat ** RestrictedIteration ne ke request terminal successes))
    extend remaining success hereBound literal =
      case iterateLiteral ne ke remaining (advanceInput request success) (advanceBound request success remaining hereBound) of
        (terminal ** (steps ** later)) => (terminal ** (S steps ** IterationStep success literal later))

    0 exposeSubset : {kind : Type} -> {0 evidence : kind -> Type} ->
      (observed : Subset kind evidence) -> observed = Element observed.fst observed.snd
    exposeSubset (Element _ _) = Refl

    consume : (remaining : Nat) -> (0 hereBound : LTE (transitionCount (inputTape request)) (inputSlot request + remaining)) ->
      (answer : PhysicalDiscoveryResult ne ke (inputTape request) (inputSlot request)) ->
      (0 literal : runInput ne ke request = answer) ->
      (terminal : DiscoveryInput initialName initialKey initial **
        (successes : Nat ** RestrictedIteration ne ke request terminal successes))
    consume _ _ (OrdinalOutside beyond) literal = finish (OrdinalOutside beyond) () literal
    consume _ _ (NotRootAtOrdinal seen negative) literal = finish (NotRootAtOrdinal seen negative) () literal
    consume _ _ (PrefixTooShort hit short) literal = finish (PrefixTooShort hit short) () literal
    consume _ _ (GuardRefused _ hit five refusal) literal = finish (GuardRefused (inputTape request) hit five refusal) () literal
    consume _ _ (CandidateTried _ hit five passed (Left refusal)) literal =
      finish (CandidateTried (inputTape request) hit five passed (Left refusal)) () literal
    consume Z hereBound (CandidateTried _ hit _ _ (Right _)) _ =
      void (LTImpliesNotGTE (rootSlotInside hit)
        (replace {p = LTE (transitionCount (inputTape request))} (plusZeroRightNeutral (inputSlot request)) hereBound))
    consume (S remaining) hereBound (CandidateTried _ hit five passed (Right observed)) literal =
      extend remaining (MkTrialSuccess hit five passed observed.fst observed.snd) hereBound
        (trans literal (cong (\stored => CandidateTried (inputTape request) hit five passed (Right stored)) (exposeSubset observed)))
