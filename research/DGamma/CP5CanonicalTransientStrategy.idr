module DGamma.CP5CanonicalTransientStrategy

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalTransientBirthOrder
import DGamma.CP5CanonicalTransientBlock
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRankObservationSpike
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

public export
0 transientFinal : TransientState
transientFinal = certifiedFinal (transientTape False)

public export
0 transientSource : Transitions transientStart transientFinal
transientSource = certifiedTrace (transientTape False)

private
0 parentSupported : isSupported @{transientNames} @{transientKeys} 0 transientFinal = True
parentSupported = rewrite cong fst (transientEndpoints False) in Refl

||| Excludes ALL native sorted results, with any support ordering and any
||| forced-root bundle, not just the separately executable packed word.
export
0 noTransientSortedTrace : (protocol : RegistrationProtocol Bool (const Unit) Unit Unit) ->
  (ordering : SupportOrderingCapital Nat Bool Unit Unit (const Unit) transientNames transientKeys transientFinal) ->
  Not (SortedClosingFreeTrace Nat Bool Unit Unit (const Unit) protocol transientNames transientKeys transientSource ordering)
noTransientSortedTrace protocol ordering sorted =
  blockRejectsTransientKey transientNames transientKeys 0 False protocol
    (sortedTrace sorted) (replayAligned (sortedPremises sorted)) (replayProvenance (sortedPremises sorted)) Refl
    (sortedBlock sorted 0 (orderComplete (orderedSupportLinearization ordering) 0 parentSupported))
    (trans (sym (keyedLabelInvariant False (birthRole transientNames 0) (sortingAdjacentDerivation sorted))) sourceBirthRoles)
