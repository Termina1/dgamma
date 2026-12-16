module DGamma.L2R108PacketRows

import Data.DPair
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3

%default total
%unbound_implicits off

||| Facts at the six physical boundaries of one original crossing.
public export
data PacketRows : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (moving : Component key value world error) -> (owner, child : name) ->
  {0 a, z : SystemState name key value world error} -> (0 tape : Transitions a z) -> Type where
  SeenRows : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 ne : DecEq name} -> {0 ke : DecEq key} -> {0 moving : Component key value world error} -> {0 owner, child : name} ->
    {0 a, b, c, d, e, z : SystemState name key value world error} ->
    {0 ins : Transition a b} -> {0 begin : Transition b c} -> {0 finish : Transition c d} ->
    {0 retire : Transition d e} -> {0 remove : Transition e z} ->
    {0 comp : Component key value world error} ->
    (0 allowedA : rootDeclaredProvisionsFree name key world error value ke moving a = True) ->
    (0 allowedB : rootDeclaredProvisionsFree name key world error value ke moving b = True) ->
    (0 allowedC : rootDeclaredProvisionsFree name key world error value ke moving c = True) ->
    (0 allowedD : rootDeclaredProvisionsFree name key world error value ke moving d = True) ->
    (0 allowedE : rootDeclaredProvisionsFree name key world error value ke moving e = True) ->
    (0 allowedZ : rootDeclaredProvisionsFree name key world error value ke moving z = True) ->
    (0 childD : lookupFiber @{ne} {name} {key} {world} {error} {value}
      child (registry d) = Just (freshFiber comp (ChildOf owner))) ->
    (0 childE : lookupFiber @{ne} {name} {key} {world} {error} {value}
      child (registry e) = Just (retireFiber (freshFiber comp (ChildOf owner)))) ->
    (0 ownerZ : (row : Fiber name key value world error ** lookupFiber @{ne} owner (registry z) = Just row)) ->
    (0 distinct : Not (owner = child)) ->
    PacketRows ne ke moving owner child (MoreTransitions ins (MoreTransitions begin (MoreTransitions finish
      (MoreTransitions retire (MoreTransitions remove NoTransitions)))))
