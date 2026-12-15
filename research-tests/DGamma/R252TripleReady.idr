module DGamma.R252TripleReady

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All three roots really can Begin at the reached cut just after the
||| Root4 insertion. Only the evaluator tag is observed for the other two.
public export
0 r252TripleReady :
  (map fst (checkedApplyAction @{r45NameEq} @{r45KeyEq} (LBegin 1) (r252TripleCut 1)) = Just LBeginTag,
   map fst (checkedApplyAction @{r45NameEq} @{r45KeyEq} (LBegin 2) (r252TripleCut 1)) = Just LBeginTag,
   map fst (checkedApplyAction @{r45NameEq} @{r45KeyEq} (LBegin 4) (r252TripleCut 1)) = Just LBeginTag)
r252TripleReady = (Refl, Refl, Refl)
