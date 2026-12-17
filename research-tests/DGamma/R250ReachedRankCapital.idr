module DGamma.R250ReachedRankCapital

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4Support
import DGamma.CP4SupportSolution
import DGamma.CP4DeletionSelectedForeignLifecycleAnchorEndpoint
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Decidable.Equality

%default total
%unbound_implicits off

||| Produce the rank, parent-rank, provider and combined acyclicity
||| premises for any genuinely reached disciplined R45 trace.
public export
0 r250ReachedRankCapital :
  {final : SystemState Nat R45Key R45Value Unit String} ->
  (reached : ReachedFromEmpty Nat R45Key Unit String R45Value r45NameEq r45KeyEq final) ->
  RegistrationDiscipline r45Protocol r45NameEq (reachTrace reached) ->
  (RegistrationProvenance r45Protocol r45NameEq (reachTrace reached),
   RegistryProtocolRanked r45Protocol r45NameEq final,
   RegistryParentRanksIncrease r45Protocol r45NameEq final,
   PrecedenceAcyclic r45NameEq final,
   SupportWellFounded r45NameEq final)
r250ReachedRankCapital {final} reached discipline =
  (provenance, ranked, parentRanks,
   disciplinedEndpointPrecedenceAcyclic r45Protocol r45NameEq r45KeyEq final reached discipline,
   supportCombinedWellFounded r45Protocol r45NameEq final ranked parentRanks)
  where
    0 provenance : RegistrationProvenance r45Protocol r45NameEq (reachTrace reached)
    provenance = registrationDisciplineProvenance r45Protocol r45NameEq (reachTrace reached) discipline

    0 ranked : RegistryProtocolRanked r45Protocol r45NameEq final
    ranked = reachedRegistryProtocolRanked r45Protocol r45NameEq r45KeyEq reached provenance

    0 parentRanks : RegistryParentRanksIncrease r45Protocol r45NameEq final
    parentRanks = reachedRegistryParentRanksIncrease r45Protocol r45NameEq r45KeyEq reached provenance
