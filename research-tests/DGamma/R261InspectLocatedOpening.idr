module DGamma.R261InspectLocatedOpening

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R258RootCursor
import DGamma.R261AdvancePrefix
import DGamma.R261AdvanceStop
import DGamma.R261InspectBodyPrefix
import DGamma.R261OpeningContact
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect a supplied located block on the reached cursor (and hence on
||| the exact tape of its replay bundle). Its Begin is the checked opening
||| at the counted cut; the body decision sees every following native cell
||| until the first Finish or refusal. No block or opening is synthesized.
public export
0 r261InspectLocatedOpening : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root : name} -> (owner : name) -> {component : Component key value world error} -> {origin, position : Nat} ->
  (packet : R258RootCursor name key world error value protocol nameEq keyEq source root component origin position) ->
  (block : LocatedOpenEpisodeBlock name key world error value nameEq keyEq owner (cursorTrace (rootCursor packet))) ->
  Either (Not (transitionCount (traceBeforeBlock block) = S position))
    (transitionCount (traceBeforeBlock block) = S position,
      Either (R261AdvanceStop owner (blockBody block))
        (word : List (Action name key value world error, RuleTag) ** R261AdvancePrefix owner (blockBody block) word))
r261InspectLocatedOpening {nameEq} owner packet block = case r261OpeningContact packet block of
  No apart => Left apart
  Yes contact => Right (contact, r261InspectBodyPrefix nameEq owner (blockBody block))
