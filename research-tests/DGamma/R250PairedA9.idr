module DGamma.R250PairedA9

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R249NoGeneratedFromRead
import DGamma.R249MatchEmptyGeneratedDomains
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import DGamma.R250PairedBirth
import DGamma.R250SourceTrace
import DGamma.R250SourceChildBirth
import DGamma.R250BirthTails
import DGamma.R250LifecycleRead
import Data.Fin
import Data.List
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact A9 on the independently evaluated pair: generated control
||| domains are both empty, while the supported generated birth is real.
public export
0 r250PairedA9 : GeneratedOrchestrationMatched Nat R45Key Unit String R45Value r45NameEq
  (r250PairedTape False) (r250PairedTape True) identityRegistrationGenerationBijection
r250PairedA9 = r249MatchEmptyGeneratedDomains identityRegistrationGenerationBijection
  (r249NoGeneratedFromRead r45NameEq (r250PairedTape False) (absent False))
  (r249NoGeneratedFromRead r45NameEq (r250PairedTape True) (absent True))
  where
    0 absent : (side : Bool) -> (ordinal, actor : Nat) -> (removal : Bool) ->
      rawClosingActionAt Nat R45Key Unit String R45Value ordinal (r250PairedTape side) =
        Just (generatedOrchestrationAction Nat R45Key Unit String R45Value removal actor) -> Void
    absent side Z actor False read = case read of Refl impossible
    absent side Z actor True read = case read of Refl impossible
    absent side (S Z) actor False read = case read of Refl impossible
    absent side (S Z) actor True read = case read of Refl impossible
    absent side (S (S Z)) actor False read = case read of Refl impossible
    absent side (S (S Z)) actor True read = case read of Refl impossible
    absent side (S (S (S Z))) actor False read = case read of Refl impossible
    absent side (S (S (S Z))) actor True read = case read of Refl impossible
    absent side (S (S (S (S Z)))) actor False read = case read of Refl impossible
    absent side (S (S (S (S Z)))) actor True read = case read of Refl impossible
    absent side (S (S (S (S (S later))))) actor False read =
      case r250LifecycleRead (fst (r250BirthTails side)) later (ORetire actor) read of Refl impossible
    absent side (S (S (S (S (S later))))) actor True read =
      case r250LifecycleRead (fst (r250BirthTails side)) later (ORemove actor) read of Refl impossible
