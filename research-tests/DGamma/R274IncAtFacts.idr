module DGamma.R274IncAtFacts

import Data.Nat
import DGamma.R274IncAt

%default total
%unbound_implicits off

public export
0 r274IncAtFacts : (wanted, position, tally : Nat) ->
  ((wanted = position -> r274IncAt wanted position tally = S tally),
   (Not (wanted = position) -> r274IncAt wanted position tally = tally))
r274IncAtFacts Z Z tally = (\_ => Refl, \different => void (different Refl))
r274IncAtFacts Z (S position) tally = (\same => absurd (sym same), \_ => Refl)
r274IncAtFacts (S wanted) Z tally = (\same => absurd same, \_ => Refl)
r274IncAtFacts (S wanted) (S position) tally =
  (\same => fst (r274IncAtFacts wanted position tally) (cong pred same),
   \different => snd (r274IncAtFacts wanted position tally) (\same => different (cong S same)))
