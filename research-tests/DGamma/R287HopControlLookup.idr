module DGamma.R287HopControlLookup

import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R264ControlRow
import DGamma.R281ReachedOASuccess
import DGamma.R282HopHistory
import DGamma.R284CertifiedOA
import DGamma.R284MovedLeftSite
import DGamma.R287MovedLeftCut

%default total
%unbound_implicits off

||| Follow the identical controlled row through one actual sealed O/A
||| hop. The action index fixes the name; the two sealed lookup fields
||| identify the row without assuming what the next guard will return.
public export
0 r287HopControlLookup :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftRequest, rightRequest, action : Action name key value world error} ->
  {left : LocatedActionOccurrence leftRequest (cursorTrace prior)} ->
  {right : LocatedActionOccurrence rightRequest (cursorTrace prior)} ->
  (controlled : name) -> O19LocalControl controlled action -> leftRequest = action ->
  (row : Fiber name key value world error) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled (registry (actionBeforeState left)) = Just row ->
  (seal : R284CertifiedOA prior left right rightOwner) -> (site : R284MovedLeftSite seal) ->
  lookupFiber {name} {key} {value} {world} {error} @{nameEq} controlled
    (registry (actionBeforeState (R284MovedLeftSite.movedLeft site))) = Just row
r287HopControlLookup {name} {key} {world} {error} {value} {nameEq} {left} controlled control request row found seal site =
  trans (cong look (r287MovedLeftCut seal site))
    (trans (sym (named (swappedMiddle (reachedDiamond step)))) (trans (reachedMovedFound step) (cong Just sameRow)))
  where
    0 step : R281ReachedOASuccess prior left right rightOwner
    step = DPair.fst seal

    0 look : SystemState name key value world error -> Maybe (Fiber name key value world error)
    look state = lookupFiber @{nameEq} controlled (registry state)

    0 sameName : reachedControlled step = controlled
    sameName = trans (sym (o19ControlOwner (reachedControl step)))
      (trans (cong actionOwner (trans (sym (controlRequest (reachedRow step))) (trans (locatedAction left) request)))
        (o19ControlOwner control))

    0 named : (state : SystemState name key value world error) ->
      lookupFiber {name} {key} {value} {world} {error} @{nameEq} (reachedControlled step) (registry state) = look state
    named state = cong (\who => lookupFiber @{nameEq} who (registry state)) sameName

    0 sameRow : reachedFiber step = row
    sameRow = justInjective (trans (sym (reachedFound step)) (trans (named (actionBeforeState left)) found))
