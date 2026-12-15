module DGamma.R250SourceTerminal

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250SourceTrace
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read the source terminal predicates without constructing a fixture bundle.
public export
0 r250SourceTerminal :
  (quiet @{r45NameEq} @{r45KeyEq} (r250Cut 12) = True,
   noFailedFibers (r250Cut 12) = True,
   SupportMatchesActive r45NameEq r45KeyEq (r250Cut 12))
r250SourceTerminal = (Refl, Refl, support)
  where
    0 support : SupportMatchesActive r45NameEq r45KeyEq (r250Cut 12)
    support Z = Refl
    support (S Z) = Refl
    support (S (S Z)) = Refl
    support (S (S (S Z))) = Refl
    support (S (S (S (S farther)))) = Refl
