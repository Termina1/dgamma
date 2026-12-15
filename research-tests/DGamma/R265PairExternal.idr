module DGamma.R265PairExternal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP3StatementChecks
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R265PairPermit
import Decidable.Equality

%default total
%unbound_implicits off

||| Match the pending root literally, with its full payload. Skip the
||| child edge on both sides only using the exact native role evidence.
public export
0 r265PairExternal : {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (root, owner : name) ->
  {first, middle, last : SystemState name key value world error} ->
  (left : Transition first middle) -> (right : Transition middle last) ->
  (payload : Component key value world error) -> transitionAction left = OInsert root Root payload ->
  (diamond : LocalRelationalDiamond name key world error value nameEq keyEq left right) ->
  R265PairPermit nameEq keyEq root owner first right ->
  SameExternalOrchestration nameEq (MoreTransitions left (MoreTransitions right NoTransitions))
    (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions))
r265PairExternal nameEq keyEq root owner left right payload rootLabel diamond permit = case permit of
  R265PermitInsert _ _ request _ _ _ _ => relate (childInsertCannotBeRoot right request)
    (childInsertCannotBeRoot (movedRight diamond) (trans (movedRightAction diamond) request))
  R265PermitControl child control row _ earlier _ => relate
    (o19ControlChildInternal nameEq right control (controlRequest row) (controlFiber row) (controlLookup row) (controlParent row))
    (o19ControlChildInternal nameEq (movedRight diamond) control (trans (movedRightAction diamond) (controlRequest row))
      (controlFiber row) earlier (controlParent row))
  where
    0 relate : Not (RootOrchestrationStep nameEq right) -> Not (RootOrchestrationStep nameEq (movedRight diamond)) ->
      SameExternalOrchestration nameEq (MoreTransitions left (MoreTransitions right NoTransitions))
        (MoreTransitions (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions))
    relate oldInternal movedInternal =
      SkipRightInternal (movedRight diamond) (MoreTransitions (movedLeft diamond) NoTransitions) movedInternal
        (MatchExternalInput (OInsert root Root payload) left (MoreTransitions right NoTransitions) (RootInsertStep rootLabel)
          (movedLeft diamond) NoTransitions (RootInsertStep (trans (movedLeftAction diamond) rootLabel))
          rootLabel (trans (movedLeftAction diamond) rootLabel)
          (SkipLeftInternal right NoTransitions oldInternal SameExternalOrchestrationEnd))
