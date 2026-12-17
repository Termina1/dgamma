module DGamma.R286VetoAtOffset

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

||| Refine the verbatim physical outcome rather than reconstructing it.
||| Only an in-range native veto other than noncontact has an inhabitant,
||| and then its own reported original offset must be exactly the budget
||| already spent on seals.
public export
0 R286VetoAtOffset :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {protocol : RegistrationProtocol key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {rightOwner : name} ->
  {first, sourceLast : SystemState name key value world error} -> {source : Transitions first sourceLast} ->
  {prior : O19ReachedCursor name key world error value protocol nameEq keyEq source} ->
  {leftAction : Action name key value world error} -> {left : LocatedActionOccurrence leftAction (cursorTrace prior)} ->
  {rightBlock : LocatedOpenEpisodeBlock name key world error value nameEq keyEq rightOwner source} ->
  Nat -> R285PhysicalAttempt prior left rightBlock -> Type
R286VetoAtOffset spent (Right (_ ** _ ** (_, Right (offset ** (_, _, Left (Right _)))))) = offset = spent
R286VetoAtOffset _ _ = Void
