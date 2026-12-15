module DGamma.L2R74NativeJoinMember

import Data.DPair
import Data.List
import Data.List.Elem
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5RootCatalog
import DGamma.L2R23GroupRanks
import DGamma.L2R74CatalogMemberAtJoin

%default total
%unbound_implicits off

||| Move the physical join member onto the genuine generated catalog,
||| retaining its ordered earlier rows (not just a rank number).
export
0 nativeJoinMember : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, final : SystemState name key value world error} -> {run : Transitions first final} ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (prior, later : List (RootCatalogEntry name key world error value)) -> (selected : RootCatalogEntry name key world error value) ->
  (0 split : scanRootCatalog 0 trail = prior ++ selected :: later) ->
  (member : Elem selected (scanRootCatalog 0 trail) ** earlierInCatalog member = prior)
nativeJoinMember trail prior later selected split =
  replace {p = \entries => (member : Elem selected entries ** earlierInCatalog member = prior)}
    (sym split) (catalogMemberAtJoin prior later selected)
