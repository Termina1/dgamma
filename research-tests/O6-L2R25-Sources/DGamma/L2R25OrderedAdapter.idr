module DGamma.L2R25OrderedAdapter

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R6ForcedScan
import DGamma.L2R20RetireSquare
import DGamma.L2R20RetireSpine
import DGamma.L2R22ArbitraryGroup
import DGamma.L2R23ChainWord
import DGamma.L2R25StableSchedule
import DGamma.L2R25StableMotion
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Source-only alphabet certificate for an old OrderedGroupTail. Combine
||| it with that spine's actual checked steps and real child lookups.
public export
data StableAlphabet : {name, key, world, error : Type} -> {value : key -> Type} ->
  (owner : name) -> (name -> Type) -> Action name key value world error -> Type where
  AllowedWait : {name, key, world, error : Type} -> {value : key -> Type} ->
    {owner : name} -> {eligible : name -> Type} -> {child : name} ->
    (0 allowed : eligible child) -> StableAlphabet {key} {world} {error} {value} owner eligible (ORetire child)
  AllowedBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
    {owner, root : name} -> {eligible : name -> Type} -> {component : Component key value world error} ->
    (0 foreign : Not (owner = root)) -> (0 separate : (child : name) -> eligible child -> Not (child = root)) ->
    StableAlphabet owner eligible (OInsert root Root component)

0 splitAlphabet : {item : Type} -> {p : item -> Type} -> (left, right : List item) ->
  All p (left ++ right) -> (All p left, All p right)
splitAlphabet [] right allItems = ([], allItems)
splitAlphabet (_ :: rest) right (first :: later) = case splitAlphabet rest right later of
  (before, afterRun) => (first :: before, afterRun)
