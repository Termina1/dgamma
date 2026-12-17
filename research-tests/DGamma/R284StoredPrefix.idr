module DGamma.R284StoredPrefix

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R267MappedCell
import DGamma.R280LeftNextCell
import DGamma.R281ReachedNextCells
import DGamma.R281ReachedOASuccess
import DGamma.R282OARequest

import DGamma.R282OARequests

import Data.List
import DGamma.CP5O19CartesianSitePlanSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R284AcceptedSites
import DGamma.R284LastCursor
import DGamma.R284OAExecution
import DGamma.R284CertifiedOA
import DGamma.R282HopHistory

%default total
%unbound_implicits off

||| Exact stored history of the last cursor for this certified execution.
||| Compose its literal successful hops. Finished and refused heads add
||| no node; the accepted branch retains the actual physical cut.
public export
0 r284StoredPrefix :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {n : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {requests : R282OARequests leftBlock rightBlock n} -> (run : R284OAExecution prior requests) ->
  (trace : FiniteAdjacentSwapDerivation name key world error value protocol nameEq keyEq
     (cursorTrace prior) (cursorTrace (r284LastCursor run)) **
    (cursorDerivation (r284LastCursor run) = o19AppendFinite (cursorDerivation prior) trace,
     o19CrossingSites trace = r284AcceptedSites run,
     finiteAdjacentSwapNodeCount trace = length (r284AcceptedSites run)))
r284StoredPrefix {name} {key} {world} {error} {value} {protocol} {nameEq} {keyEq}
    {leftOwner} {rightOwner} {first} {sourceLast} {source} {leftBlock} {rightBlock} {prior} run =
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
      {n : Nat} -> {requests : R282OARequests leftBlock rightBlock n} -> (tree : R284OAExecution cursor requests) ->
      Prefix cursor (r284LastCursor tree) (r284AcceptedSites tree)
    walk cursor R284Finished = idle cursor
    walk cursor (R284Refused _ _ _ _) = idle cursor
    walk cursor (R284Accepted images _ (step ** cert) _ later) =
      case cert of
        (headHistory, site, single, _) =>
          prepend cursor (nextCursor step) (r284LastCursor later) (locatedActionOrdinal (mappedHit (reachedLeft images)))
            (nonEmptyToFiniteAdjacentSwapDerivation (nextNodeStep step)) headHistory site single
            (walk (nextCursor step) later)
