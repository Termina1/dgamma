module DGamma.R253TripleActionClass

import DGamma.Calculus
import DGamma.R45BareDiamondDisciplineCounterexamplePositive

%default total
%unbound_implicits off

||| Fixture policy, justified below from authentic source reads: no
||| controls, no generated 1/4, and only the expected component at Root4.
public export
0 R253TripleActionClass : Action Nat R45Key R45Value Unit String -> Type
R253TripleActionClass (ORetire _) = Void
R253TripleActionClass (ORemove _) = Void
R253TripleActionClass (OInsert 4 Root component) = (component = r45Child)
R253TripleActionClass (OInsert child (ChildOf _) _) = (Not (child = 1), Not (child = 4))
R253TripleActionClass _ = Unit
