module DGamma.R250SourceBirthCoordinates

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
import DGamma.R250SourceChildBirth
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Native predecessor reads: parent generation 0@0 opens at 3, then
||| yields child generation 3@4 at position zero of that activation.
public export
0 r250SourceBirthCoordinates :
  registrationEventAt @{r45NameEq} (registrationOrdinal (fst r250SourceChildBirth))
    (advanceRegistrationIndex @{r45NameEq} 3 (transitionAction (r250NativeEdge 3))
      (advanceRegistrationIndex @{r45NameEq} 2 (transitionAction (r250NativeEdge 2))
        (advanceRegistrationIndex @{r45NameEq} 1 (transitionAction (r250NativeEdge 1))
          (advanceRegistrationIndex @{r45NameEq} 0 (transitionAction (r250NativeEdge 0))
            emptyRegistrationIndex)))) 3 0 r45Child =
    MkRegistrationEvent 3 0 r45Child (MkRegistrationGeneration 3 4)
      (Just (MkRegistrationActivation (MkRegistrationGeneration 0 0) 3)) 0
r250SourceBirthCoordinates = Refl
