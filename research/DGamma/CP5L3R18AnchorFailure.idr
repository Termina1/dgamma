module DGamma.CP5L3R18AnchorFailure

%default total
%unbound_implicits off

||| Native activation coordinates are (parent raw, parent birth, Begin).
||| Do not guess missing correspondences or select the first duplicate.
public export
data L3R18AnchorFailure
  = L3R18MissingAnchor Nat Nat Nat
  | L3R18DuplicateAnchor Nat Nat Nat
  | L3R18SharedClassCollision Nat
