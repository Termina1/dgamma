module DGamma.L2R91AcceptedParentPath

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Positive certificate for the exact finite parent walk of the checker.
||| A step names the observed row and retains the actual cycle-test result.
||| There is no constructor for exhausted fuel, absent rows or a repeated parent.
public export
data AcceptedParentPath : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (cells : Registry name key value world error) -> Nat -> List name -> name -> Type where
  PathRoot : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {cells : Registry name key value world error} ->
    {fuel : Nat} -> {seen : List name} -> {current : name} ->
    (row : Fiber name key value world error) ->
    (0 resident : lookupFiber @{ne} {name} {key} {world} {error} {value} current cells = Just row) ->
    (0 atRoot : fiberParent row = Root) ->
    AcceptedParentPath {name} {key} {world} {error} {value} ne cells (S fuel) seen current
  PathChild : {name, key, world, error : Type} -> {value : key -> Type} ->
    {ne : DecEq name} -> {cells : Registry name key value world error} ->
    {fuel : Nat} -> {seen : List name} -> {current : name} ->
    (row : Fiber name key value world error) -> (parent : name) ->
    (0 resident : lookupFiber @{ne} {name} {key} {world} {error} {value} current cells = Just row) ->
    (0 atParent : fiberParent row = ChildOf parent) ->
    (0 notSeen : elemDec @{ne} parent seen = False) ->
    (tail : AcceptedParentPath {name} {key} {world} {error} {value} ne cells fuel (parent :: seen) parent) ->
    AcceptedParentPath {name} {key} {world} {error} {value} ne cells (S fuel) seen current
