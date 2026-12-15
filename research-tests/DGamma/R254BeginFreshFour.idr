module DGamma.R254BeginFreshFour

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19OpeningPropagationSpike
import DGamma.CP5RankedEarlyApplicabilitySpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Fresh keyless Root4 enables the real checked Begin at any well-formed
||| cut with that exact row. The resolver is the actual empty dependency view.
public export
0 r254BeginFreshFour : (cut : SystemState Nat R45Key R45Value Unit String) ->
  registryWellFormed @{r45NameEq} @{r45KeyEq} cut = True ->
  lookupFiber {name = Nat} {key = R45Key} {value = R45Value} {world = Unit} {error = String}
    @{r45NameEq} 4 (registry cut) = Just (freshFiber r45Child Root) ->
  CheckedEarlyApplication Nat R45Key Unit String R45Value r45NameEq r45KeyEq cut (LBegin 4) LBeginTag
r254BeginFreshFour cut wellFormed found = o19CheckObservedRawMove r45NameEq r45KeyEq (LBegin 4) LBeginTag cut wellFormed
  (MkRawActivationMove (MkSystemState (worldState cut) (replaceBinding @{r45NameEq} 4
    (setFiberLifecycle (freshFiber r45Child Root) (Reloading [] id EmptyView)) (registry cut)))
    (rewrite found in Refl))
