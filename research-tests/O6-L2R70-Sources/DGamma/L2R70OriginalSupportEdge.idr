module DGamma.L2R70OriginalSupportEdge

import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R70OriginalEndpointRows
import DGamma.L2R70OriginalRowShape
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Invert both halves of Equation 62 at the original endpoint. The only
||| possible edges are parent0→Child3 and False-provider5→consumer6.
export
0 originalSupportEdge : {state : SystemState Nat Bool (\_ => Unit) Unit String} -> (rows : OriginalEndpointRows state) ->
  {lower, upper : Nat} -> SupportEdge (fst fixtureDictionaries) state lower upper ->
  Either (lower = 0, upper = 3) (lower = 5, upper = 6)
originalSupportEdge rows {lower} {upper} (SupportParent edge) =
  case originalRowShape rows upper (childFiber edge) (childFound edge) of
    (parentCase, _, _) => Left (parentCase lower (childParent edge))
originalSupportEdge rows {lower} {upper} (SupportPrecedence edge) =
  case originalRowShape rows upper (consumerFiber edge) (consumerFound edge) of
    (_, consumerCase, _) => case consumerCase (edgeKey edge) (consumerDeclares edge) of
      (consumer6, wantedFalse) => case originalRowShape rows lower (providerFiber edge) (providerFound edge) of
        (_, _, providerCase) => Right (providerCase (replace {p = \k => Elem k
          (dependencies (componentProvisions (fiberComponent (providerFiber edge))))} wantedFalse (providerDeclares edge)), consumer6)
