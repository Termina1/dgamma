module DGamma.R254SwapOrderOwners

import DGamma.CP5O19SurfaceSpike
import DGamma.R254DistinctHeadPair
import DGamma.R254DistinctHeadPairExact
import Decidable.Equality

%default total
%unbound_implicits off

||| The authentic order swap determines the two actors through its own
||| order equations. No equality of safety/decomposition witnesses is used.
public export
0 r254SwapOrderOwners :
  {item : Type} -> (eq : DecEq item) -> {before, after : List item} ->
  (swap : AdjacentActorOrderSwap item before after) ->
  r254DistinctHeadPair eq before after = Just (actorLeft swap, actorRight swap)
r254SwapOrderOwners eq swap = rewrite actorBeforeExact swap in rewrite actorAfterExact swap in
  r254DistinctHeadPairExact eq (actorPrefix swap) (actorLeft swap) (actorRight swap) (actorDistinct swap) (actorSuffix swap)
