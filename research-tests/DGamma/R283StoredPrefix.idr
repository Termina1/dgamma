module DGamma.R283StoredPrefix

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlActivationSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R236ReselectionGeometry
import DGamma.R247ControlPhase
import DGamma.R259ActivationKind
import DGamma.R259ReadActivation
import DGamma.R264ControlRow
import DGamma.R264RegistrationRow
import DGamma.R267MapCell
import DGamma.R267MappedCell
import DGamma.R279BodyOrchestrationAt
import DGamma.R280LeftNextCell
import DGamma.R281CarrySealedCursor
import DGamma.R281InspectReachedActivation
import DGamma.R281InspectReachedLeft
import DGamma.R281MapOriginalNextCells
import DGamma.R281MeasureReachedContact
import DGamma.R281ReachedLeftRefusal
import DGamma.R281ReachedNextCells
import DGamma.R281ReachedOARefusal
import DGamma.R281ReachedOASuccess
import DGamma.R281ReplayReachedOACell
import DGamma.R282OAOutcome
import DGamma.R282OARequest

import DGamma.R282OARequests

import Data.List
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R282AcceptedSites
import DGamma.R282LastCursor
import DGamma.R282OAExecution
import DGamma.R282SealedHop

import DGamma.R282AcceptedHistoryObligation

%default total
%unbound_implicits off

||| Assemble the stored history of the exact last cursor if every accepted
||| dispatch supplies the exact one-hop history equation. A refusal adds
||| no node. This consumer does not establish the supplied bridge itself.
public export
0 r283StoredPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  (0 readHead : R282AcceptedHistoryObligation) ->
  {n : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {requests : R282OARequests leftBlock rightBlock n} -> (run : R282OAExecution prior requests) ->
  (trace : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
     (cursorTrace prior) (cursorTrace (r282LastCursor run)) **
    (cursorDerivation (r282LastCursor run) = o19AppendFinite (cursorDerivation prior) trace,
     o19CrossingSites trace = r282AcceptedSites run,
     finiteAdjacentSwapNodeCount trace = length (r282AcceptedSites run)))
r283StoredPrefix {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq}
    {leftOwner} {rightOwner} {first} {sourceLast} {source} {leftBlock} {rightBlock} readHead {prior} run =
  walk prior run
  where
    0 Cursor : Type
    Cursor = O19ReachedCursor name key world error value protocol nameEq keyEq source

    0 Derivation : {a, b : SystemState name key value world error} -> Transitions first a -> Transitions first b -> Type
    Derivation from to = FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq from to

    0 rightUnit : {a, b : SystemState name key value world error} -> {from : Transitions first a} -> {to : Transitions first b} ->
      (steps : Derivation from to) -> o19AppendFinite steps FiniteAdjacentSwapDone = steps
    rightUnit FiniteAdjacentSwapDone = Refl
    rightUnit {to} (FiniteAdjacentSwapStep tape front left right later orientation diamond node _ rest) =
      cong (\suffix => FiniteAdjacentSwapStep tape front left right later orientation diamond node to suffix) (rightUnit rest)

    0 appendAssoc : {a, b, c, d : SystemState name key value world error} ->
      {ta : Transitions first a} -> {tb : Transitions first b} -> {tc : Transitions first c} -> {td : Transitions first d} ->
      (x : Derivation ta tb) -> (y : Derivation tb tc) -> (z : Derivation tc td) ->
      o19AppendFinite (o19AppendFinite x y) z = o19AppendFinite x (o19AppendFinite y z)
    appendAssoc FiniteAdjacentSwapDone _ _ = Refl
    appendAssoc {td} (FiniteAdjacentSwapStep tape front left right tail orientation diamond node _ rest) y z =
      cong (\suffix => FiniteAdjacentSwapStep tape front left right tail orientation diamond node td suffix) (appendAssoc rest y z)

    0 Prefix : (cursor, terminal : Cursor) -> List Nat -> Type
    Prefix cursor terminal sites =
      (trace : Derivation (cursorTrace cursor) (cursorTrace terminal) **
        (cursorDerivation terminal = o19AppendFinite (cursorDerivation cursor) trace,
         o19CrossingSites trace = sites,
         finiteAdjacentSwapNodeCount trace = length sites))

    0 idle : (cursor : Cursor) -> Prefix cursor cursor []
    idle cursor = (FiniteAdjacentSwapDone ** (sym (rightUnit (cursorDerivation cursor)), Refl, Refl))

    0 prepend : (cursor, reached, terminal : Cursor) -> (p : Nat) -> {sites : List Nat} ->
      (one : Derivation (cursorTrace cursor) (cursorTrace reached)) ->
      (0 headHistory : cursorDerivation reached = o19AppendFinite (cursorDerivation cursor) one) ->
      (0 site : o19CrossingSites one = [p]) -> (0 single : finiteAdjacentSwapNodeCount one = 1) ->
      Prefix reached terminal sites -> Prefix cursor terminal (p :: sites)
    prepend cursor reached terminal p one headHistory site single (later ** (tailHistory, exactSites, count)) =
      (o19AppendFinite one later **
        (trans tailHistory (trans (cong (\head => o19AppendFinite head later) headHistory)
          (appendAssoc (cursorDerivation cursor) one later)),
         trans (o19AppendFiniteSites one later)
           (trans (cong (\before => before ++ o19CrossingSites later) site) (cong (p ::) exactSites)),
         trans (o19AppendFiniteCount one later) (cong2 (+) single count)))

    0 walk : (cursor : Cursor) ->
      {n : Nat} -> {requests : R282OARequests leftBlock rightBlock n} -> (tree : R282OAExecution cursor requests) ->
      Prefix cursor (r282LastCursor tree) (r282AcceptedSites tree)
    walk cursor R282Finished = idle cursor
    walk cursor (R282Refused _ _ _ _) = idle cursor
    walk cursor (R282Accepted {request} images _ step dispatched later) =
      prepend cursor (nextCursor step) (r282LastCursor later) (locatedActionOrdinal (mappedHit (reachedLeft images)))
        (DPair.fst (r282SealedHop step))
        (readHead {leftBlock} {rightBlock} cursor request images step dispatched)
        (Builtin.fst (DPair.snd (r282SealedHop step)))
        (Builtin.fst (Builtin.snd (DPair.snd (r282SealedHop step))))
        (walk (nextCursor step) later)
