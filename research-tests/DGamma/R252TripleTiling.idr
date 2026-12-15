module DGamma.R252TripleTiling

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R247InspectOutsideLifecycle
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R251AfterChild
import DGamma.R251AfterParent
import DGamma.R251ChildEpisode
import DGamma.R251FinishEpisode
import DGamma.R251ParentEpisode
import DGamma.R251ReadJust
import DGamma.R251RootLeading
import DGamma.R251SerialEpisode
import DGamma.R251SerialTiling
import DGamma.R252TripleAfterRoots
import DGamma.R252TripleCut
import DGamma.R252TripleEpisodes
import DGamma.R252TripleTails
import DGamma.R252ThirdRootGap
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Tiling owned by the one native tape. The Child3/Root1 boundary
||| contains the real Root4 insertion. All moved root gaps are empty.
public export
0 r252TripleTiling : R251SerialTiling r45NameEq r45KeyEq [0,3,1,2,4] r251RootLeading r252TripleAfterRoots
r252TripleTiling = R251SerialNext r251RootLeading r251ParentEpisode NoTransitions afterParent
  (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 0 r251RootLeading) Refl))
  (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 0 afterParent) Refl)) Refl
  (R251SerialNext r251AfterParent r251ChildEpisode r252ThirdRootGap (fst r252TripleTails)
    (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 3 r251AfterParent) Refl))
    (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 3 (appendTransitions r252ThirdRootGap (fst r252TripleTails))) Refl)) Refl
    (R251SerialNext leading1 (fst r252TripleEpisodes) NoTransitions (fst (snd r252TripleTails))
      (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 1 leading1) Refl))
      (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 1 (fst (snd r252TripleTails))) Refl)) Refl
      (R251SerialNext leading2 (fst (snd r252TripleEpisodes)) NoTransitions (snd (snd r252TripleTails))
        (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 2 leading2) Refl))
        (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 2 (snd (snd r252TripleTails))) Refl)) Refl
        (R251SerialNext leading4 (snd (snd r252TripleEpisodes)) NoTransitions NoTransitions
          (fst (r251ReadJust (r247InspectOutsideLifecycle r45NameEq 4 leading4) Refl)) NoLifecycleByEnd Refl R251SerialEnd))))
  where
    0 afterParent : Transitions (r250Cut 6) (r252TripleCut 7)
    afterParent = MoreTransitions (beginTransition (episodeBegin r251ChildEpisode))
      (appendTransitions (episodeBody r251ChildEpisode) (appendTransitions r252ThirdRootGap (fst r252TripleTails)))

    0 extend : {actor : Nat} -> {cursor : SystemState Nat R45Key R45Value Unit String} ->
      Transitions (r250Cut 0) cursor ->
      (episode : R251SerialEpisode Nat R45Key Unit String R45Value r45NameEq r45KeyEq actor cursor) ->
      Transitions (r250Cut 0) (episodeEndState episode)
    extend before episode = appendTransitions (appendTransitions before
      (MoreTransitions (beginTransition (episodeBegin episode)) (episodeBody episode))) NoTransitions

    0 leading1 : Transitions (r250Cut 0) (r252TripleCut 1)
    leading1 = appendTransitions r251AfterChild r252ThirdRootGap

    0 leading2 : Transitions (r250Cut 0) (r252TripleCut 3)
    leading2 = extend leading1 (fst r252TripleEpisodes)

    0 leading4 : Transitions (r250Cut 0) (r252TripleCut 5)
    leading4 = extend leading2 (fst (snd r252TripleEpisodes))
