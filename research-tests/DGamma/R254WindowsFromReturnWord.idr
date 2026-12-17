module DGamma.R254WindowsFromReturnWord

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254FilteredBlockWidth
import DGamma.R254FirstPolicyIndex
import DGamma.R254FirstReturnLabelWord
import DGamma.R254LifeBy
import DGamma.R254OpeningIndex
import DGamma.R254ReachedBlockLifeBy
import Data.List
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Read genuine window geometry from the proved returned word. Root1
||| occupies [11,13); Root4 occupies [13,15), and no states are equated.
public export
0 r254WindowsFromReturnWord :
  {first, last : SystemState Nat R45Key R45Value Unit String} -> {tape : Transitions first last} ->
  ActionRegistrationReplayCorrespondence Nat R45Key Unit String R45Value r252TripleTape tape ->
  o19ActionWord tape = r254FirstReturnLabelWord ->
  (one : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq 1 tape) ->
  (four : LocatedOpenEpisodeBlock Nat R45Key Unit String R45Value r45NameEq r45KeyEq 4 tape) ->
  (transitionCount (traceBeforeBlock one) = 11, actorBlockTransitionCount one = 2,
   transitionCount (traceBeforeBlock four) = 13, actorBlockTransitionCount four = 2)
r254WindowsFromReturnWord origins word one four =
  (justInjective (trans (sym (r254OpeningIndex one)) (cong (r254FirstPolicyIndex (r254LifeBy r45NameEq 1)) word)),
   trans (r254FilteredBlockWidth one (r254ReachedBlockLifeBy origins (\same => case same of Refl impossible) one))
     (cong (\labels => length (filter (r254LifeBy r45NameEq 1) labels)) word),
   justInjective (trans (sym (r254OpeningIndex four)) (cong (r254FirstPolicyIndex (r254LifeBy r45NameEq 4)) word)),
   trans (r254FilteredBlockWidth four (r254ReachedBlockLifeBy origins (\same => case same of Refl impossible) four))
     (cong (\labels => length (filter (r254LifeBy r45NameEq 4) labels)) word))
