module DGamma.R247SupportWordDecision

import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Position-sensitive comparison of two actual supported words using the
||| supplied name dictionary. Set equality is not used as word equality.
public export
r247SupportWordDecision : {name : Type} -> (nameEq : DecEq name) ->
  (left, right : List name) -> Dec (left = right)
r247SupportWordDecision nameEq [] [] = Yes Refl
r247SupportWordDecision nameEq [] (_ :: _) = No (\same => case same of Refl impossible)
r247SupportWordDecision nameEq (_ :: _) [] = No (\same => case same of Refl impossible)
r247SupportWordDecision nameEq (a :: as) (b :: bs) = case decEq @{nameEq} a b of
  No different => No (\same => different (fst (consInjective same)))
  Yes first => case r247SupportWordDecision nameEq as bs of
    No different => No (\same => different (snd (consInjective same)))
    Yes rest => Yes (cong2 (::) first rest)
