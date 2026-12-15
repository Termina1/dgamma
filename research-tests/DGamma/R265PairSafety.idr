module DGamma.R265PairSafety

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianInsertionSpike
import DGamma.R264ControlRow
import DGamma.R265PairPermit
import DGamma.R265RootControlDiscipline
import DGamma.R265RootControlSafety
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the native safety record, not a purported permission that
||| bypasses its insertion licensing or control-prefix scan.
public export
0 r265PairSafety : {name, key, world, error : Type} -> {value : key -> Type} ->
  (protocol : RegistrationProtocol key value world error) -> (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {initial, first, middle, last, final : SystemState name key value world error} ->
  (source : Transitions initial final) -> (front : Transitions initial first) ->
  (left : Transition first middle) -> (right : Transition middle last) -> (rest : Transitions last final) ->
  appendTransitions front (MoreTransitions left (MoreTransitions right rest)) = source ->
  ReplayInvariantBundle name key world error value protocol nameEq keyEq source ->
  (root, owner : name) -> (payload : Component key value world error) -> transitionAction left = OInsert root Root payload ->
  R265PairPermit nameEq keyEq root owner first right ->
  (safety : OrchestrationSwapSafety name key world error value protocol nameEq keyEq left right **
    AlignedTransitions name key world error value nameEq keyEq (MoreTransitions (earlyRight safety) NoTransitions))
r265PairSafety {name} protocol nameEq keyEq source front left right rest split bundle root owner payload rootLabel permit =
  case permit of
    R265PermitInsert child part request _ foreignChild foreignParent early =>
      o19InsertionPairSafetyObserved nameEq keyEq protocol root child Root (ChildOf owner) payload part
        source front left right rest split bundle rootLabel request foreignChild
        (\_, rootHasParent => case rootHasParent of Refl impossible) (requiresForeignParent foreignParent) early
    R265PermitControl child control row _ _ early =>
      r265RootControlSafety protocol nameEq keyEq front left right
        (r265RootControlDiscipline protocol nameEq keyEq source front left right rest split bundle root payload rootLabel
          control (controlRequest row)) control (controlRequest row) early
  where
    0 requiresForeignParent : Not (owner = root) -> (licensor : name) -> ChildOf owner = ChildOf licensor -> Not (root = licensor)
    requiresForeignParent apart licensor claim same = apart (trans (getOwner owner licensor claim) (sym same))
      where
        0 getOwner : (leftName, rightName : name) -> ChildOf leftName = ChildOf rightName -> leftName = rightName
        getOwner _ _ Refl = Refl
