module DGamma.R285SweepLeftDisplacement

import Data.List
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R279BodyOrchestrationAt
import DGamma.R284MovedLeftSite
import DGamma.R285PendingLeft
import DGamma.R285Sweep
import DGamma.R285SweepLast
import DGamma.R285SweepSites

%default total
%unbound_implicits off

||| The terminal pending left advances by exactly the number of literal
||| successful crossings; the blocked or fuel boundary does not move it.
public export
0 r285SweepLeftDisplacement :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {leftOwner, rightOwner : name} ->
  {first, sourceLast, l0, l1 : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {leftBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq leftOwner source} ->
  {leftCell : Transition l0 l1} -> {role : R279BodyOrchestrationAt leftBlock leftCell} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  {fuel : Nat} -> {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {pending : R285PendingLeft prior role} -> (run : R285Sweep role rightBlock fuel prior pending) ->
  locatedActionOrdinal (pendingHit (DPair.snd (r285SweepLast run))) =
    length (r285SweepSites run) + locatedActionOrdinal (pendingHit pending)
r285SweepLeftDisplacement R285FuelEnd = Refl
r285SweepLeftDisplacement (R285Blocked _ _ _) = Refl
r285SweepLeftDisplacement {pending} (R285Advanced _ _ _ _ _ _ _ _ moved _ rest) =
  trans (r285SweepLeftDisplacement rest)
    (trans (cong (length (r285SweepSites rest) +) (movedLeftAt moved))
      (addNext (length (r285SweepSites rest)) (locatedActionOrdinal (pendingHit pending))))
  where
    0 addNext : (a, b : Nat) -> a + S b = S (a + b)
    addNext Z _ = Refl
    addNext (S a) b = cong S (addNext a b)
