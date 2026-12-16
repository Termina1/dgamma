module DGamma.CP5L3R62CarryInstalled

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R56ForeignPath
import DGamma.CP5L3R60EpisodeOrigin
import DGamma.CP5L3R61CapturedBlock
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R62ActorAt
import DGamma.CP5L3R62ExtendBlock
import DGamma.CP5L3R62ExtendStamp
import DGamma.CP5L3R62ProgramAt
import DGamma.CP5L3R62ProgramInstalled
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Refocus an unchanged capture block after a checked installed hop.
||| The transfer and destination row are supplied by the actual edge reader;
||| the new stamp preserves the old Begin by construction.
public export
0 l3r62CarryInstalled :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {actor : name} ->
  {first, before, afterState, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {physical : Transitions first before} -> {selected : List (L3R61Forward whole)} ->
  {component : Component key value world error} -> {parent : Parent name} -> {bit : Bool} ->
  {table : OwnedTable key value (componentProvisions component)} ->
  {undo : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {life : Lifecycle key value world error name (dependencies (componentDependencies component)) (componentProvisions component)} ->
  (stamp : L3R60EpisodeOrigin nameEq keyEq actor whole physical) ->
  L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal (episodeBegin stamp)) component before
    (actionAfterState (episodeBegin stamp)) id undo selected ->
  (action : Action name key value world error) -> (tag : RuleTag) ->
  (0 checked : checkedApplyAction @{nameEq} @{keyEq} action before = Just (tag, afterState)) ->
  (0 found : lookupFiber @{nameEq} actor (registry afterState) = Just (MkFiber component parent bit table life)) ->
  L3R62ProgramAt {name} {whole} component selected undo life ->
  L3R56ForeignPath keyEq actor whole (projectEffectState @{nameEq} before) (projectEffectState @{nameEq} afterState) ->
  L3R62ActorAt nameEq keyEq actor whole (appendTransitions physical (MoreTransitions (Fired nameEq keyEq action tag checked) NoTransitions)) selected
l3r62CarryInstalled {name} {nameEq} {keyEq} {actor} {whole} {afterState} {physical} {selected}
    {component} {parent} {bit} {table} {undo} {life} stamp block action tag checked found program transfer =
  case l3r62ExtendStamp stamp action tag checked
      (trans (installedAtFound nameEq actor afterState (MkFiber component parent bit table life) found) (l3r62ProgramInstalled program)) of
    (nextStamp ** sameBegin) => L3R62On nameEq keyEq actor whole _ found program nextStamp
      (replace {p = \opening => L3R61CapturedBlock nameEq keyEq actor whole (locatedActionOrdinal opening) component afterState
        (actionAfterState opening) id undo selected} (sym sameBegin) (l3r62ExtendBlock block transfer))
