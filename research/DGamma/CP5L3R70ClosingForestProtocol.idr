module DGamma.CP5L3R70ClosingForestProtocol

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7NoKeyEffectsEqual
import DGamma.CP5L3R7NoKeyStableObserved
import DGamma.CP5L3R7NoKeyTransformationsTotal
import DGamma.CP5L3R14OutputCertificate
import DGamma.CP5L3R14OutputsCommute
import DGamma.CP5L3R14RankGraph
import DGamma.CP5L3R14CatalogRank
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14StrictIfRanked
import DGamma.CP5L3R14TagSignature
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R70ClosingForest
import DGamma.Metatheory
import Data.List.Quantifiers
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

public export
forestCatalog : Nat -> Maybe ForestComponent
forestCatalog Z = Just forestMiddle
forestCatalog (S Z) = Just forestLeaf
forestCatalog (S (S _)) = Nothing

public export
forestRanks : List (List (Maybe Nat), Nat)
forestRanks = [([Just 0, Nothing], 0), ([Just 0, Nothing, Nothing], 0), ([Just 1], 1), ([], 2)]

public export
0 forestRankGraph : L3R14RankGraph forestRanks forestCatalog
forestRankGraph = [[LTESucc LTEZero, ()], [LTESucc LTEZero, (), ()], [LTESucc (LTESucc LTEZero)], []]

public export
forestProtocol : RegistrationProtocol Void (const Unit) Unit Void
forestProtocol = l3r14VoidKeyProtocol forestRanks forestCatalog forestRankGraph

||| All native generators, including checked orchestration and inverse maps,
||| are defined on every effect origin. There are no keys and one ambient
||| value, so they commute and preserve the native outcome/continuation law.
export
0 forestIndependent : (side : Bool) ->
  TraceIndependent Nat Void Unit Void (const Unit) forestKeys (forestTrace side)
forestIndependent side = MkTraceIndependent
  (\_, _, _, l, r => l3r14OutputsCommute forestKeys
    (runTraceEffectTransformation l) (runTraceEffectTransformation r) (output l) (output r))
  (\_, _, _, stage, other, origin => case output other origin of
    (after ** (observed, _)) => l3r7NoKeyStableObserved forestKeys stage
      (runTraceEffectTransformation other) origin (Just after) observed)
  where
    0 output : {actor : Nat} ->
      (transform : TraceEffectTransformation Nat Void Unit Void (const Unit) actor (forestTrace side)) ->
      L3R14OutputCertificate forestKeys (runTraceEffectTransformation transform)
    output transform origin = case l3r7NoKeyTransformationsTotal transform origin of
      (after ** observed) => (after ** (observed, l3r7NoKeyEffectsEqual forestKeys after origin))
