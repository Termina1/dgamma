module DGamma.CP5L3R14RankGraphEdge

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP5L3R14CatalogRank
import DGamma.CP5L3R14RankGraph
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14SignatureRankListed
import DGamma.CP5L3R14StrictIfRanked
import DGamma.CP5L3R14TagFromStep
import DGamma.CP5L3R14TagSignature
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Nat

%default total
%unbound_implicits off

||| Lift the static graph to the exact CP3 yielded-rank law, using the
||| actual source step and catalog image. No assumption of fixture identity.
public export
0 l3r14RankGraphEdge : {world, error : Type} -> {value : Void -> Type} ->
  (rows : List (List (Maybe Nat), Nat)) ->
  (catalog : Nat -> Maybe (Component Void value world error)) ->
  L3R14RankGraph rows catalog ->
  (parent, child : Component Void value world error) ->
  (step : StepEffect Void value world error
    (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
  (tag, parentRank, childRank : Nat) ->
  Elem step (componentProgram parent) ->
  l3r14SignatureRank rows (l3r14TagSignature parent) = Just parentRank ->
  l3r14SignatureRank rows (l3r14TagSignature child) = Just childRank ->
  registrationYieldTag step = Just tag -> catalog tag = Just child ->
  LT parentRank childRank
l3r14RankGraphEdge rows catalog graph parent child step tag parentRank childRank
  source parentRanked childRanked stepTag cataloged =
  replace {p = l3r14StrictIfRanked parentRank}
    (the (l3r14CatalogRank rows catalog (registrationYieldTag step) = Just childRank)
      (rewrite stepTag in rewrite cataloged in childRanked))
    (indexAll (l3r14TagFromStep source)
      (indexAll (l3r14SignatureRankListed rows (l3r14TagSignature parent) parentRank parentRanked) graph))
