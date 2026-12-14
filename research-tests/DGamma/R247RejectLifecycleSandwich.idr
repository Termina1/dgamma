module DGamma.R247RejectLifecycleSandwich

import DGamma.R247AcceptLifecycleRun
import Data.List

%default total
%unbound_implicits off

||| A selected/foreign/selected triple is rejected in any surrounding
||| native context, regardless of earlier selected or foreign phases.
public export
0 r247RejectLifecycleSandwich :
  (seen, closed : Bool) -> (front, tail : List (Maybe Bool)) ->
  r247AcceptLifecycleRun seen closed (front ++ (Just True :: Just False :: Just True :: tail)) = False
r247RejectLifecycleSandwich seen closed [] tail = case closed of
  False => Refl
  True => Refl
r247RejectLifecycleSandwich seen closed (Nothing :: rest) tail = r247RejectLifecycleSandwich seen closed rest tail
r247RejectLifecycleSandwich seen closed (Just mark :: rest) tail = case mark of
  True => case closed of
    False => r247RejectLifecycleSandwich True False rest tail
    True => Refl
  False => case seen of
    False => r247RejectLifecycleSandwich False closed rest tail
    True => r247RejectLifecycleSandwich True True rest tail
