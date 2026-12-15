module DGamma.R250PairedBirth

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.R250PairedTape
import DGamma.R250SourceTrace
import DGamma.R250SourceChildBirth

%default total
%unbound_implicits off

||| The two births reuse the same actual dependent prefix and insert;
||| their suffixes are the separately checked native executions.
public export
0 r250PairedBirth : (side : Bool) ->
  (birth : LocatedGeneratedRegistration 3 0 r45Child (r250PairedTape side) **
    registrationGeneration birth = MkRegistrationGeneration 3 4)
r250PairedBirth side =
  (MkLocatedGeneratedRegistration (r250Cut 4) (r250Cut 5)
    (beforeRegistration (fst r250SourceChildBirth)) (registrationTransition (fst r250SourceChildBirth))
    (MoreTransitions (r250NativeEdge 5) (MoreTransitions (r250NativeEdge 6)
      (MoreTransitions (r250NativeEdge 7) (r250MovedSuffix side)))) Refl Refl ** Refl)
