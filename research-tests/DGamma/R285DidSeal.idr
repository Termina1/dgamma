module DGamma.R285DidSeal

import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5O19CartesianCursorSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.R281ReachedOARefusal
import DGamma.R284CertifiedOA
import DGamma.R285PhysicalAttempt
import DGamma.R285StoredOrdinal

%default total
%unbound_implicits off

||| Distinguish a seal from a stop without discarding the indexed
||| outcome. The sweep keeps the latter, not this Boolean alone.
public export
0 r285DidSeal :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftAction : Action name key value world error} ->
  {left : LocatedActionOccurrence leftAction (cursorTrace prior)} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  R285PhysicalAttempt prior left rightBlock -> Bool
r285DidSeal (Left _) = False
r285DidSeal (Right (_ ** _ ** (_, Left _))) = False
r285DidSeal (Right (_ ** _ ** (_, Right (_ ** (_, _, Left _))))) = False
r285DidSeal (Right (_ ** _ ** (_, Right (_ ** (_, _, Right _))))) = True
