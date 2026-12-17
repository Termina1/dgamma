module DGamma.CP5L3R21ExternalCorrespondence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CoupleExternalBirths
import DGamma.CP5L3R12ExternalInputWord
import DGamma.CP5L3R12PairExternalWords
import DGamma.CP5L3R21ExternalWord
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.Metatheory
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Exact preserved external action order and exact external root-stamp
||| coupling at the historical map, independently of generated matching.
public export
0 l3r21ExternalCorrespondence :
  ( SameExternalOrchestration (the (DecEq Nat) %search)
      (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True))),
    ExternalRootBirthCorrespondence (snd l3r21FixedMaps) 0
      (DPair.fst (DPair.snd (l3r21RetainedReach False))) 0 (DPair.fst (DPair.snd (l3r21RetainedReach True))) )
l3r21ExternalCorrespondence =
  ( l3r12PairExternalWords (l3r21ExternalWord False) (l3r21ExternalWord True),
    l3r12CoupleExternalBirths {mapping = snd l3r21FixedMaps}
      (l3r21ExternalWord False) (l3r21ExternalWord True) rootStamp )
  where
    0 rootStamp : (site, actor : Nat) -> (component : Component Void (const Unit) Unit Void) ->
      Elem (site, OInsert actor Root component)
        [(0, OInsert 0 Root (l3r7FixtureComponent 1)), (1, OInsert 4 Root (l3r7FixtureComponent 2))] ->
      generationForward (snd l3r21FixedMaps) (MkRegistrationGeneration actor site) = MkRegistrationGeneration actor site
    rootStamp _ _ _ Here = Refl
    rootStamp site actor component (There later) = step later Refl
      where
        0 transport : (born, named : Nat) -> 1 = born -> 4 = named ->
          generationForward (snd l3r21FixedMaps) (MkRegistrationGeneration named born) = MkRegistrationGeneration named born
        transport _ _ Refl Refl = Refl

        0 step : {row : (Nat, Action Nat Void (const Unit) Unit Void)} ->
          Elem row [(1, OInsert 4 Root (l3r7FixtureComponent 2))] ->
          row = (site, OInsert actor Root component) ->
          generationForward (snd l3r21FixedMaps) (MkRegistrationGeneration actor site) = MkRegistrationGeneration actor site
        step Here exact = transport site actor (cong fst exact) (cong (actionOwner . snd) exact)
        step (There rest) _ = void (uninhabited rest)
