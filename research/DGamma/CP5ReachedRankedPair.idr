module DGamma.CP5ReachedRankedPair

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5ReachedDemand
import DGamma.CP5ReachedEpisodeInputs
import DGamma.CP5ReachedPairProgram
import DGamma.Metatheory
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Rank induction on physical matched providers, not on permutations of
||| maps or on separated ownership guessed off the original tapes.
export
0 reachedRankedPair :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, endL, endR : SystemState name key value world error} -> {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  {protocol : RegistrationProtocol key value world error} -> ReachedEpisodeInputs protocol inputs ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  (bound : Nat) -> {rank : Nat} -> registrationRank protocol component = Just rank -> LT rank bound ->
  (ownedValues tableL = ownedValues (peerUndoTable pair), undoL = peerStoredUndo pair)
reachedRankedPair cap pair Z ranked smaller = case smaller of _ impossible
reachedRankedPair {keyEq} cap pair (S bound) ranked (LTESucc below) =
  reachedPairProgram pair (reachedAligned (physicalLeft cap)) (reachedAligned (physicalRight cap))
    (reachedValid0 (physicalLeft cap)) (reachedEmpty0 (physicalLeft cap))
    (reachedSilent (physicalLeft cap)) (reachedSilent (physicalRight cap))
    (\wanted, position => case reachedDemand pair cap wanted position of
      (_ ** provider ** lower ** _ ** observed ** (providerRank, ownRank, smaller, leftRead, rowRead, rightRead)) =>
        (observed ** (leftRead, trans rightRead
          (trans (sym (cong (lookupBinding @{keyEq} wanted)
            (fst (reachedRankedPair cap provider bound providerRank
              (belowVia (replace {p = LT lower} (justInjective (trans (sym ownRank) ranked)) smaller) below))))) rowRead))))
  where
    0 belowVia : {lower, current, ceiling : Nat} -> LTE lower current -> LTE current ceiling -> LTE lower ceiling
    belowVia LTEZero _ = LTEZero
    belowVia (LTESucc low) (LTESucc high) = LTESucc (belowVia low high)
