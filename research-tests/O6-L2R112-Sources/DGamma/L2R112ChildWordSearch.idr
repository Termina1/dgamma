module DGamma.L2R112ChildWordSearch

import Data.List
import Data.Maybe
import DGamma.Calculus
import DGamma.L2R104WordAt

%default total
%unbound_implicits off

||| Search the real action word for a fixed raw name, regardless of the
||| parent (including Root) or component at that insertion.
public export
data ChildWordSearch : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
  (0 child : name) -> (0 word : List (Action name key value world error)) -> Type where
  WordHasChild : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 child : name} -> {0 word : List (Action name key value world error)} ->
    (slot : Nat) -> (0 parent : Parent name) -> (0 payload : Component key value world error) ->
    (0 read : wordAt slot word = Just (OInsert child parent payload)) -> ChildWordSearch child word
  WordLacksChild : {0 name, key, world, error : Type} -> {0 value : key -> Type} ->
    {0 child : name} -> {0 word : List (Action name key value world error)} ->
    (0 absent : (slot : Nat) -> (parent : Parent name) -> (payload : Component key value world error) ->
      wordAt slot word = Just (OInsert child parent payload) -> Void) -> ChildWordSearch child word
