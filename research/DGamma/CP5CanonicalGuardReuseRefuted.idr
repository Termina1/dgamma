module DGamma.CP5CanonicalGuardReuseRefuted

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalTransientBirthOrder
import DGamma.CP5CanonicalTransientCommonReplay
import DGamma.CP5CanonicalTransientInputs
import DGamma.CP5CanonicalTransientStrategy
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5UniqueRawNameInsertions
import Decidable.Equality

%default total
%unbound_implicits off

||| Only a necessary word-level consequence of a common literal-adjacent
||| normal form. It does NOT require contiguous episodes or root priority;
||| it even drops the usual endpoint/replay-capital conclusion. The root/child
||| birth roles of one fixed external parent and one key must agree.
public export
record CommonGuardedBirthWord (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (ne : DecEq name) (ke : DecEq key)
  {initial, finalL, finalR : SystemState name key value world error}
  (left : Transitions initial finalL) (right : Transitions initial finalR) (externalParent : name) (shared : key) where
  constructor MkCommonGuardedBirthWord
  reachedL : SystemState name key value world error
  reachedR : SystemState name key value world error
  sortedL : Transitions initial reachedL
  sortedR : Transitions initial reachedR
  routeL : FiniteAdjacentSwapDerivation name key world error value protocol ne ke left sortedL
  routeR : FiniteAdjacentSwapDerivation name key world error value protocol ne ke right sortedR
  sameKeyRoles : birthRoles ne ke externalParent shared sortedL = birthRoles ne ke externalParent shared sortedR

||| Positive hypotheses are kept intact: from-empty full native replay capital,
||| closing-freeness and uniqueness, with separate root and A9 control order.
||| A deterministic literal-adjacent normalizer with a common word implies
||| this weaker two-trace spec for every observable key/external parent.
public export
CommonLiteralGuardNormalization : (name, key, world, error : Type) -> (value : key -> Type) -> Type
CommonLiteralGuardNormalization name key world error value =
  (ne : DecEq name) -> (ke : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  (initial, endL, endR : SystemState name key value world error) ->
  (left : Transitions initial endL) -> (right : Transitions initial endR) ->
  ReplayInvariantBundle name key world error value protocol ne ke left ->
  ReplayInvariantBundle name key world error value protocol ne ke right ->
  ClosingFreeTraceShape name key world error value ne ke left -> ClosingFreeTraceShape name key world error value ne ke right ->
  UniqueRawNameInsertions name key world error value ne ke left -> UniqueRawNameInsertions name key world error value ne ke right ->
  (sameInputs : SameOrchestrationModuloGenerated ne ke left right) ->
  GeneratedOrchestrationMatched name key world error value ne left right (generatedGenerationBijection sameInputs) ->
  (parent : name) -> (shared : key) -> CommonGuardedBirthWord name key world error value protocol ne ke left right parent shared

||| Source reuse orientations are not determined by the two coupled input
||| projections. Either whole lifetime may be scheduled first, but the loser
||| in that choice cannot pass the winner by single-step adjacent diamonds.
export
0 noGeneralCommonLiteralGuardNormalization : Not (CommonLiteralGuardNormalization Nat Bool Unit Unit (const Unit))
noGeneralCommonLiteralGuardNormalization candidate = case transientInputAgreement of
  (inputs ** a9) => eliminate (candidate transientNames transientKeys transientProtocol transientStart transientFinal packedFinal
    transientSource packedSource transientReplayCapital packedReplayCapital transientShape packedShape
    (transientUniqueNames False) (transientUniqueNames True) inputs a9 0 False)
  where
    0 eliminate : CommonGuardedBirthWord Nat Bool Unit Unit (const Unit) transientProtocol transientNames transientKeys
      transientSource packedSource 0 False -> Void
    eliminate witness = noCommonTransientReplayWord transientProtocol (routeL witness) (routeR witness) (sameKeyRoles witness)
