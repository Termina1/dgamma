module DGamma.CP5L3R18PoolMatch

%default total
%unbound_implicits off

||| Cardinality of matching entries in the supplied finite pool, not in
||| every possible execution. Even a duplicated pool entry is not unique.
public export
data L3R18PoolMatch : Type -> Type where
  L3R18Unmatched : {0 candidate : Type} -> L3R18PoolMatch candidate
  L3R18OnlyInPool : {0 candidate : Type} -> candidate -> L3R18PoolMatch candidate
  L3R18Ambiguous : {0 candidate : Type} -> candidate -> candidate -> List candidate -> L3R18PoolMatch candidate
