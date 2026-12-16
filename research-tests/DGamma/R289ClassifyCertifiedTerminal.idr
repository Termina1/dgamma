module DGamma.R289ClassifyCertifiedTerminal

import Data.Maybe
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R279BodyOrchestrationAt
import DGamma.R281InspectReachedActivation
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R285PhysicalAttempt
import DGamma.R285ReplayPhysicalOA
import DGamma.R285StoredOrdinal
import DGamma.R286VetoAtOffset
import DGamma.R288TerminalReadback
import DGamma.R289FirstOrchestration
import DGamma.R289TerminalRefusal

%default total
%unbound_implicits off

||| At a charged local stop, both readbacks refer to the same inner
||| call at the same dependent right hit. An accepted seal cannot be
||| that call's actual local refusal, so retain the original role.
public export
0 r289ClassifyCertifiedTerminal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  (role : R279BodyOrchestrationAt leftBlock leftCell) ->
  (left : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace prior)) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) ->
  (spent : Nat) -> (seen : R285PhysicalAttempt prior left block) ->
  R286VetoAtOffset {prior} {left} {rightBlock = block} spent seen ->
  R289TerminalRefusal prior role left block seen ->
  R288TerminalReadback prior role left block seen ->
  R289FirstOrchestration prior left block spent seen
r289ClassifyCertifiedTerminal {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq} {rightOwner} {source} {leftCell}
    prior role left block spent seen stop refused readback =
  classify prior left spent seen stop refused readback
  where
    0 disjoint : {a, b : Type} -> {x : a} -> {y : b} -> Left {b} x = Right {a} y -> Void
    disjoint Refl impossible

    0 reconcile :
      {refusal, success, guard, obstruction, goal : Type} ->
      (0 actual : Either refusal success) -> (reason : refusal) ->
      (0 refused : actual = Left reason) ->
      Either obstruction (guard, (seal : success ** actual = Right seal)) ->
      (obstruction -> goal) -> goal
    reconcile _ _ _ (Left original) keep = keep original
    reconcile {refusal} {success} _ reason refused (Right (_, (seal ** accepted))) _ =
      void (disjoint {a = refusal} {b = success} {x = reason} {y = seal} (trans (sym refused) accepted))

    0 classify :
      (reached : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
      (pending : LocatedActionOccurrence (transitionAction leftCell) (cursorTrace reached)) ->
      (offset : Nat) -> (attempt : R285PhysicalAttempt reached pending block) ->
      R286VetoAtOffset {prior = reached} {left = pending} {rightBlock = block} offset attempt ->
      R289TerminalRefusal reached role pending block attempt ->
      R288TerminalReadback reached role pending block attempt ->
      R289FirstOrchestration reached pending block offset attempt
    classify _ _ _ (Left _) no _ _ = no
    classify _ _ _ (Right (_ ** _ ** (_, Left _))) no _ _ = no
    classify _ _ _ (Right (_ ** _ ** (_, Right (_ ** (_, _, Right _))))) no _ _ = no
    classify _ _ _ (Right (_ ** _ ** (_, Right (_ ** (_, _, Left (Left _)))))) no _ _ = no
    classify reached pending _ (Right (_ ** right ** (_, Right (_ ** (_, _, Left (Right reason)))))) at refused readback =
      reconcile
        {refusal = R281ReachedOARefusal nameEq keyEq pending right rightOwner}
        {success = R284CertifiedOA reached pending right rightOwner}
        (r285ReplayPhysicalOA reached role rightOwner pending right) (Right reason) refused readback
        (\(positive, original, nonPaper) => (at, positive, original, nonPaper))
