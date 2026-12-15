module DGamma.R251ReadJust

import Data.Maybe

%default total
%unbound_implicits off

||| Consume positive observation without losing the exact returned value.
public export
0 r251ReadJust : {result : Type} -> (observed : Maybe result) ->
  isJust observed = True -> (returned : result ** observed = Just returned)
r251ReadJust Nothing positive = case positive of Refl impossible
r251ReadJust (Just returned) positive = (returned ** Refl)
