module DGamma.R272ReadStoppedHead

import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.R239PhysicalTail
import DGamma.R240SealedHead
import DGamma.R258RootCursor
import DGamma.R266CoreHeadSite
import DGamma.R266CoreSites
import DGamma.R266NativeAdvance
import DGamma.R266PairRefusal
import DGamma.R266ResidualEnd
import DGamma.R266ResidualPrefix
import DGamma.R266ResidualTerminal
import DGamma.R272RemainingRequest
import DGamma.R272StoppedHead

%default total
%unbound_implicits off

||| Positive remaining request selects the actual stop constructor.
||| Successful earlier moves contribute history, not another refusal.
public export
0 r272ReadStoppedHead : {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} -> {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {initial, final, start, bound : SystemState name key value world error} -> {source : Transitions initial final} ->
  {root, owner : name} -> {component : Component key value world error} -> {origin, at, width : Nat} ->
  {old : R258RootCursor name key world error value protocol nameEq keyEq source root component origin at} ->
  {core : Transitions start bound} -> (walk : R266ResidualPrefix old owner core width) ->
  {untried : Nat} -> (0 positive : r272RemainingRequest walk = S untried) -> R272StoppedHead owner (r266ResidualEnd walk)
r272ReadStoppedHead (R266WidthDone _) Refl impossible
r272ReadStoppedHead (R266WidthStop {edge} sites head tag refusal) _ =
  MkR272StoppedHead (transitionAction edge) (transitionTag edge) head tag (r266CoreHeadSite sites) refusal
r272ReadStoppedHead (R266WidthMove sites head tag crossed later) positive =
  read (r266ResidualEnd later) Refl (r272ReadStoppedHead later positive)
  where
    0 read : (seen : R266ResidualTerminal (returnedRoot crossed)) -> (0 observed : r266ResidualEnd later = seen) ->
      R272StoppedHead owner seen -> R272StoppedHead owner (r266ResidualEnd (R266WidthMove sites head tag crossed later))
    read (MkR266ResidualTerminal _ _ _) observed (MkR272StoppedHead request rule stopped nativeRule stoppedSite reason) =
      rewrite observed in MkR272StoppedHead request rule stopped nativeRule stoppedSite reason
