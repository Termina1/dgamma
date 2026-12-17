module DGamma.L2R71ReleaseAtBirth

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R21Episode

%default total
%unbound_implicits off

||| A local ReleaseEpisode license for a specific proposed/reached birth.
||| The episode ends at the birth's actual source and its whole prefix is
||| the birth's own prefix. This is separate from production ATTACH, which
||| additionally requires a correctly ordered containing bundle on the run.
public export
0 ReleaseAtBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  LocatedActionOccurrence (OInsert root Root comp) run -> Type
ReleaseAtBirth {name} {key} {world} {error} {value} {first} ne ke root comp birth =
  (actor : name ** episode : ReleaseEpisode name key world error value ne ke actor comp first (actionBeforeState birth) **
    episodePrefixTrace episode = beforeActionOccurrence birth)
