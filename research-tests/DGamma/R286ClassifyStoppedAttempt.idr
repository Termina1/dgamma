module DGamma.R286ClassifyStoppedAttempt

import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R285DidSeal
import DGamma.R285PhysicalAttempt
import DGamma.R285StoredOrdinal
import DGamma.R286AdjacentOriginAt
import DGamma.R286PhysicalHeadRoom
import DGamma.R286VetoAtOffset

%default total
%unbound_implicits off

||| On any non-sealing observation with budget left and a serial pending
||| slot, end and original-range guards cannot be the reason, nor can the
||| native noncontact guard. Refine the original attempt in place.
public export
0 r286ClassifyStoppedAttempt :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  (prior : O19ReachedCursor name key world error value protocol nameEq keyEq source) ->
  {leftAction : Action name key value world error} -> (left : LocatedActionOccurrence leftAction (cursorTrace prior)) ->
  (rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source) -> (spent : Nat) ->
  S (locatedActionOrdinal left) = transitionCount (traceBeforeBlock rightBlock) + spent ->
  LT spent (actorBlockTransitionCount rightBlock) ->
  All (\site => LT site (locatedActionOrdinal left)) (o19CrossingSites (cursorDerivation prior)) ->
  (attempt : R285PhysicalAttempt prior left rightBlock) ->
  (0 stopped : r285DidSeal {prior} {left} {rightBlock} attempt = False) ->
  R286VetoAtOffset {prior} {left} {rightBlock} spent attempt
r286ClassifyStoppedAttempt {name} {key} {world} {error} {value} prior left rightBlock spent physical inside sites attempt stopped =
  classify attempt stopped
  where
    0 before : Nat
    before = transitionCount (traceBeforeBlock rightBlock)

    0 leftAt : Nat
    leftAt = locatedActionOrdinal left

    0 absolute : {action : Action name key value world error} ->
      (right : LocatedActionOccurrence action (cursorTrace prior)) -> locatedActionOrdinal right = S leftAt ->
      r285StoredOrdinal prior right = before + spent
    absolute right adjacent = r286AdjacentOriginAt prior leftAt (before + spent) physical sites right adjacent

    0 classify : (actual : R285PhysicalAttempt prior left rightBlock) ->
      (0 openStop : r285DidSeal {prior} {left} {rightBlock} actual = False) ->
      R286VetoAtOffset {prior} {left} {rightBlock} spent actual
    classify (Left endpoint) _ = succNotLTEpred (replace {p = LTE (S (S leftAt))} (sym endpoint)
      (r286PhysicalHeadRoom prior rightBlock leftAt spent physical inside))
    classify (Right (_ ** right ** (adjacent, Left (Left below)))) _ =
      LTImpliesNotGTE below (replace {p = LTE before} (sym (absolute right adjacent)) (lteAddRight before))
    classify (Right (_ ** right ** (adjacent, Left (Right above)))) _ =
      LTImpliesNotGTE
        (replace {p = \at => LT at (before + actorBlockTransitionCount rightBlock)} (sym (absolute right adjacent))
          (replace {p = \at => LTE at (before + actorBlockTransitionCount rightBlock)} (sym (plusSuccRightSucc before spent))
            (plusLteMonotoneLeft before (S spent) (actorBlockTransitionCount rightBlock) inside))) above
    classify (Right (_ ** _ ** (adjacent, Right (_ ** (_, _, Left (Left noncontact)))))) _ =
      noncontact (sym adjacent)
    classify (Right (_ ** right ** (adjacent, Right (offset ** (_, originalAt, Left (Right _)))))) _ =
      addLeftInjective before offset spent (trans originalAt (absolute right adjacent))
    classify (Right (_ ** _ ** (_, Right (_ ** (_, _, Right _))))) openStop = absurd openStop
