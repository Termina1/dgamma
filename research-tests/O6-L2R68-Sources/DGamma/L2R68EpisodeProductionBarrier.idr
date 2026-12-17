module DGamma.L2R68EpisodeProductionBarrier

import Data.List
import Decidable.Equality
import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R21Episode
import DGamma.L2R32NativeBarriers
import DGamma.L2R32ProductionCut
import DGamma.Metatheory

%default total
%unbound_implicits off

||| The release episode's last checked Remove still held the overlapping
||| declaration at its actual source despite the row being retired.
export
0 episodeProductionBarrier : {name, key, world, error : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {owner : name} -> {comp : Component key value world error} ->
  {a, b : SystemState name key value world error} ->
  (ep : ReleaseEpisode name key world error value ne ke owner comp a b) ->
  ProductionBirthBarrier ne ke comp (episodePrefixTrace ep)
episodeProductionBarrier {ne} {ke} {comp} ep = replace {p = ProductionBirthBarrier ne ke comp}
  (appendTransitionsAssociative (priorToBegin ep) (MoreTransitions (beginTransition (checkedBegin ep)) (beforeRelease ep))
    (MoreTransitions (releaseEdge ep) NoTransitions))
  (beforeRemoveBlocksBirth ne ke (childRemoved ep) comp
    (appendTransitions (priorToBegin ep) (MoreTransitions (beginTransition (checkedBegin ep)) (beforeRelease ep)))
    (releaseEdge ep) Refl (activeDeclaration ep) (removalSourceLookup ep) (releasedProvision ep)
      (rootWantsKey ep) (childHadKey ep))
