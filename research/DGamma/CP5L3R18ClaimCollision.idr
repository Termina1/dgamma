module DGamma.CP5L3R18ClaimCollision

%default total
%unbound_implicits off

||| Distinguish two kinds of collisions before attempting a raw bijection.
||| Different birth ordinals for one raw name do not remove a raw collision.
public export
data L3R18ClaimCollision = L3R18RepeatedSource Nat | L3R18RepeatedTarget Nat
