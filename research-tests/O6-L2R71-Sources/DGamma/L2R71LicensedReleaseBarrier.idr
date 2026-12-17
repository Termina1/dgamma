module DGamma.L2R71LicensedReleaseBarrier

import Data.DPair
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R21Episode
import DGamma.L2R32ProductionCut
import DGamma.L2R68EpisodeProductionBarrier
import DGamma.L2R71ReleaseAtBirth

%default total
%unbound_implicits off

||| A matched release license yields the physical provision barrier at
||| its Remove. The same kind of barrier may arise without any license
||| (e.g. a root-input control); no converse or ATTACH is inferred.
export
0 licensedReleaseBarrier : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) -> (root : name) -> (comp : Component key value world error) ->
  (birth : LocatedActionOccurrence (OInsert root Root comp) run) ->
  (0 license : ReleaseAtBirth ne ke root comp birth) ->
  ProductionBirthBarrier ne ke comp (beforeActionOccurrence birth)
licensedReleaseBarrier ne ke root comp birth (_ ** episode ** exact) =
  replace {p = ProductionBirthBarrier ne ke comp} exact (episodeProductionBarrier episode)
