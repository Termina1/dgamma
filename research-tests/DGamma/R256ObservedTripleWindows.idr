module DGamma.R256ObservedTripleWindows

import DGamma.Calculus
import DGamma.CP3
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19ReplayObservationSpike
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R252RouteFinite
import DGamma.R252RouteOutput
import DGamma.R252TripleBlocks
import DGamma.R252TripleCut
import DGamma.R252TripleTape
import DGamma.R254FilteredBlockWidth
import DGamma.R254FirstPolicyIndex
import DGamma.R254LifeBy
import DGamma.R254OpeningIndex
import DGamma.R254ReachedBlockLifeBy
import DGamma.R255SecondReturnLabelWord
import DGamma.R256TripleObservations
import Data.List
import Data.List.Elem
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Read the native windows from the final decomposition of this output.
public export
0 r256ObservedTripleWindows :
  {premises : ReplayInvariantBundle Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq r252TripleTape} ->
  {unique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape} ->
  (observations : R256TripleObservations premises unique) ->
  (transitionCount (traceBeforeBlock (decomposedBlock (routeBlocks (observedOutput observations)) 2 (There (There Here)))) = 9,
   actorBlockTransitionCount (decomposedBlock (routeBlocks (observedOutput observations)) 2 (There (There Here))) = 2,
   transitionCount (traceBeforeBlock (decomposedBlock (routeBlocks (observedOutput observations)) 4 (There (There (There Here))))) = 11,
   actorBlockTransitionCount (decomposedBlock (routeBlocks (observedOutput observations)) 4 (There (There (There Here)))) = 2,
   transitionCount (traceBeforeBlock (decomposedBlock (routeBlocks (observedOutput observations)) 1 (There (There (There (There Here)))))) = 13,
   actorBlockTransitionCount (decomposedBlock (routeBlocks (observedOutput observations)) 1 (There (There (There (There Here))))) = 2)
r256ObservedTripleWindows observations =
  flatten (window 2 (There (There Here)) (\same => case same of Refl impossible) 9 Refl Refl)
    (window 4 (There (There (There Here))) (\same => case same of Refl impossible) 11 Refl Refl)
    (window 1 (There (There (There (There Here)))) (\same => case same of Refl impossible) 13 Refl Refl)
  where
    0 flatten : {a, b, c, d, e, f : Type} -> (a, b) -> (c, d) -> (e, f) -> (a, b, c, d, e, f)
    flatten (x, y) (z, w) (u, v) = (x, y, z, w, u, v)

    0 window : (actor : Nat) -> (member : Elem actor [0,3,2,4,1]) -> Not (actor = 0) -> (start : Nat) ->
      r254FirstPolicyIndex (r254LifeBy r45NameEq actor) r255SecondReturnLabelWord = Just start ->
      length (filter (r254LifeBy r45NameEq actor) r255SecondReturnLabelWord) = 2 ->
      (transitionCount (traceBeforeBlock (decomposedBlock (routeBlocks (observedOutput observations)) actor member)) = start,
       actorBlockTransitionCount (decomposedBlock (routeBlocks (observedOutput observations)) actor member) = 2)
    window actor member nonzero start openAt count =
      (justInjective (trans (sym (r254OpeningIndex (decomposedBlock (routeBlocks (observedOutput observations)) actor member)))
        (trans (cong (r254FirstPolicyIndex (r254LifeBy r45NameEq actor)) (observedWord observations)) openAt)),
       trans (r254FilteredBlockWidth (decomposedBlock (routeBlocks (observedOutput observations)) actor member)
         (r254ReachedBlockLifeBy (finiteDerivationOccurrenceCorrespondence (r252RouteFinite (observedOutput observations))) nonzero
           (decomposedBlock (routeBlocks (observedOutput observations)) actor member)))
         (trans (cong (\word => length (filter (r254LifeBy r45NameEq actor) word)) (observedWord observations)) count))
