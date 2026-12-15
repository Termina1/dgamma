module DGamma.R252TripleCut

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Candidate coordinates after the genuine R250 supported prefix: one
||| root insertion, then three ordinary Begin/Finish episodes. The edges
||| are checked separately; entries in this state table are not evidence.
public export
r252TripleCut : Nat -> SystemState Nat R45Key R45Value Unit String
r252TripleCut Z = r250Cut 8
r252TripleCut (S position) = MkSystemState () (cut position)
  where
    base : Registry Nat R45Key R45Value Unit String
    base = insertBinding @{r45NameEq} 4 (freshFiber r45Child Root) (registry (r250Cut 8)) Refl

    setRoot : Nat -> Lifecycle R45Key R45Value Unit String Nat [] r45Spec ->
      Registry Nat R45Key R45Value Unit String -> Registry Nat R45Key R45Value Unit String
    setRoot actor stage = replaceBinding @{r45NameEq} actor (MkFiber r45Child Root False emptyOwned stage)

    opened : Lifecycle R45Key R45Value Unit String Nat [] r45Spec
    opened = Reloading [] id EmptyView

    active : Lifecycle R45Key R45Value Unit String Nat [] r45Spec
    active = Active id EmptyView

    cut : Nat -> Registry Nat R45Key R45Value Unit String
    cut Z = base
    cut (S Z) = setRoot 1 opened base
    cut (S (S Z)) = setRoot 1 active base
    cut (S (S (S Z))) = setRoot 2 opened (setRoot 1 active base)
    cut (S (S (S (S Z)))) = setRoot 2 active (setRoot 1 active base)
    cut (S (S (S (S (S Z))))) = setRoot 4 opened (setRoot 2 active (setRoot 1 active base))
    cut (S (S (S (S (S (S rest)))))) = setRoot 4 active (setRoot 2 active (setRoot 1 active base))
