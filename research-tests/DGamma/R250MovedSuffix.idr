module DGamma.R250MovedSuffix

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250RightFirstCuts
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Independent evaluations from the same reached cut. In the right-first
||| branch the final checked Finish really returns cut 12. This is not an
||| output of the O19 selector and assumes no endpoint equality.
public export
0 r250MovedSuffix : Bool -> Transitions (r250Cut 8) (r250Cut 12)
r250MovedSuffix False = MoreTransitions (r250NativeEdge 8)
  (MoreTransitions (r250NativeEdge 9)
    (MoreTransitions (r250NativeEdge 10) (MoreTransitions (r250NativeEdge 11) NoTransitions)))
r250MovedSuffix True =
  MoreTransitions (Fired {before = r250Cut 8} {afterState = r250RightFirstCut 1}
    r45NameEq r45KeyEq (LBegin 2) LBeginTag Refl)
    (MoreTransitions (Fired {before = r250RightFirstCut 1} {afterState = r250RightFirstCut 2}
      r45NameEq r45KeyEq (LAdvance 2) LFinishTag Refl)
      (MoreTransitions (Fired {before = r250RightFirstCut 2} {afterState = r250RightFirstCut 3}
        r45NameEq r45KeyEq (LBegin 1) LBeginTag Refl)
        (MoreTransitions (Fired {before = r250RightFirstCut 3} {afterState = r250Cut 12}
          r45NameEq r45KeyEq (LAdvance 1) LFinishTag Refl) NoTransitions)))
