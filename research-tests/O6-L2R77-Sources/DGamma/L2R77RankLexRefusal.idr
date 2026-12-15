module DGamma.L2R77RankLexRefusal

%default total
%unbound_implicits off

||| Refusal of the exact rank check, not a claim about a different rank.
public export
data RankLexRefusal : Type where
  CatalogOrdersDiffer : RankLexRefusal
  RankOutsideCatalog : RankLexRefusal
  WrongNameAtRank : (expected, observed : Nat) -> RankLexRefusal
  EarlierDistanceChanged : (old, new : Nat) -> RankLexRefusal
  SelectedDistanceNotStrict : (old, new : Nat) -> RankLexRefusal
  AfterEqualDistance : RankLexRefusal -> RankLexRefusal
