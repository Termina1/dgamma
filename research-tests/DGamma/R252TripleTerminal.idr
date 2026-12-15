module DGamma.R252TripleTerminal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native terminal checks at the exact end of all three root lifecycles.
public export
0 r252TripleTerminal :
  (quiet @{r45NameEq} @{r45KeyEq} (r252TripleCut 7) = True,
   noFailedFibers (r252TripleCut 7) = True,
   SupportMatchesActive r45NameEq r45KeyEq (r252TripleCut 7))
r252TripleTerminal = (Refl, Refl, support)
  where
    0 support : SupportMatchesActive r45NameEq r45KeyEq (r252TripleCut 7)
    support Z = Refl
    support (S Z) = Refl
    support (S (S Z)) = Refl
    support (S (S (S Z))) = Refl
    support (S (S (S (S Z)))) = Refl
    support (S (S (S (S (S farther))))) = Refl
