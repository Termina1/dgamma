module DGamma.R248SwapOrderWitness

import DGamma.CP3
import DGamma.CP5O19SurfaceSpike
import Data.List
import Data.List.Elem

%default total
%unbound_implicits off

||| Membership and before-order at the exact occurrences identified by
||| the adjacency certificate (not independent first-occurrence guesses).
public export
0 r248SwapOrderWitness :
  {name : Type} -> {source, target : List name} -> (swap : AdjacentActorOrderSwap name source target) ->
  (Elem (actorLeft swap) source, Elem (actorRight swap) source, BeforeIn (actorLeft swap) (actorRight swap) source)
r248SwapOrderWitness swap = rewrite actorBeforeExact swap in before (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorSuffix swap)
  where
    0 before : (prior : List name) -> (first, second : name) -> (rest : List name) ->
      (Elem first (prior ++ first :: second :: rest), Elem second (prior ++ first :: second :: rest),
       BeforeIn first second (prior ++ first :: second :: rest))
    before [] first second rest = (Here, There Here, BeforeHere Here)
    before (_ :: prior) first second rest = case before prior first second rest of
      (left, right, order) => (There left, There right, BeforeThere order)
