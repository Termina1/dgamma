module DGamma.R250WindowMeasures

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
import DGamma.R250SourceWindows
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Native measurements only: prefix before Begin, body width, and
||| prefix through the body. The last number is an exclusive boundary.
public export
0 r250WindowMeasures : (actor : Nat) -> (present : Elem actor [0,3,1,2]) ->
  (transitionCount (traceBeforeBlock (r250SourceWindows actor present)),
   transitionCount (blockBody (r250SourceWindows actor present)),
   transitionCount (prefixThroughBlock (r250SourceWindows actor present))) =
  (case actor of
    Z => (3,2,6)
    S Z => (8,1,10)
    S (S Z) => (10,1,12)
    S (S (S Z)) => (6,1,8)
    S (S (S (S farther))) => (0,0,0))
r250WindowMeasures Z present = Refl
r250WindowMeasures (S Z) present = Refl
r250WindowMeasures (S (S Z)) present = Refl
r250WindowMeasures (S (S (S Z))) present = Refl
r250WindowMeasures (S (S (S (S farther)))) present = case present of
  Here impossible
  There Here impossible
  There (There Here) impossible
  There (There (There Here)) impossible
  There (There (There (There absent))) => absurd absent
