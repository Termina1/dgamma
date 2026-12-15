module DGamma.R266RunResidualPrefix

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R264CoreCell
import DGamma.R265ReachedHead
import DGamma.R266CoreHeadSite
import DGamma.R266CoreSites
import DGamma.R266JudgeCoreHead
import DGamma.R266NativeAdvance
import DGamma.R266PairRefusal
import DGamma.R266ResidualPrefix
import DGamma.R266ShiftCoreSites
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Attempt up to the requested width, bounded by the literal source core.
||| A refusal ends the traversal; a success re-reads the remaining slots
||| on that success's returned tape before looking at the next pair.
public export
0 r266RunResidualPrefix : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> (owner : name) -> {component : Component key value world error} -> {origin, position : Nat} ->
  (old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (core : Transitions start bound) -> (width : Nat) -> (0 room : LTE width (transitionCount core)) ->
  (0 readRole : {before, next : SystemState name key value world error} -> {edge : Transition before next} ->
    OccursIn edge core -> R264CoreCell nameEq keyEq owner edge) ->
  R266CoreSites core (cursorTrace (rootCursor old)) (S position) -> R266ResidualPrefix old owner core width
r266RunResidualPrefix owner old core Z _ _ sites = R266WidthDone sites
r266RunResidualPrefix owner old (MoreTransitions edge rest) (S more) (LTESucc room) readRole sites =
  case r265ReachedHead old (r266CoreHeadSite sites) of
    (head ** rule) => case r266JudgeCoreHead old (readRole OccursHere) (r266CoreHeadSite sites) head rule of
      Left refusal => R266WidthStop sites head rule refusal
      Right advance => R266WidthMove sites head rule advance
        (r266RunResidualPrefix owner (returnedRoot advance) rest more room (\occ => readRole (OccursLater occ))
          (r266ShiftCoreSites old sites advance))
