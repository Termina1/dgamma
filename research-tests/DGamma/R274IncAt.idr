module DGamma.R274IncAt

%default total
%unbound_implicits off

||| One crossing contributes to one occurrence only at the same ordinal.
||| Structural equality here is on coordinates, not action values.
public export
r274IncAt : (wanted, position, tally : Nat) -> Nat
r274IncAt Z Z tally = S tally
r274IncAt Z (S _) tally = tally
r274IncAt (S _) Z tally = tally
r274IncAt (S wanted) (S position) tally = r274IncAt wanted position tally
