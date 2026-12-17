module DGamma.R250LeadingRootTrail

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.List
import Data.Nat
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| For a native keyless prefix entirely made of root inserts, its end is
||| available and every earlier cut crosses a constitutive root input.
||| Build the availability trail over the actual dependent transitions.
public export
0 r250LeadingRootTrail : (component : Component R45Key R45Value Unit String) ->
  {initial, final : SystemState Nat R45Key R45Value Unit String} -> (front : Transitions initial final) ->
  ((ordinal : Nat) -> LT ordinal (transitionCount front) ->
    (root : Nat ** payload : Component R45Key R45Value Unit String **
      rawClosingActionAt Nat R45Key Unit String R45Value ordinal front = Just (OInsert root Root payload))) ->
  (trail : AvailabilityTrace Nat R45Key Unit String R45Value front **
    (rootCutCompatible Nat R45Key Unit String R45Value r45NameEq r45KeyEq component (transitionCount front) trail = True,
     (earlier : Nat) -> LT earlier (transitionCount front) ->
     rootCutCompatible Nat R45Key Unit String R45Value r45NameEq r45KeyEq component earlier trail = False))
r250LeadingRootTrail component front rootAt = build front rootAt
  where
    0 free : (candidate : Component R45Key R45Value Unit String) ->
      (state : SystemState Nat R45Key R45Value Unit String) ->
      rootDeclaredProvisionsFree Nat R45Key Unit String R45Value r45KeyEq candidate state = True
    free (MkComponent deps (MkCoeffectSpec [] distinct) program) state =
      visit (registryFibers {name = Nat} {key = R45Key} {value = R45Value} {world = Unit} {error = String} (registry state))
      where
        0 visit : (rows : List (Binding Nat (FiberAt Nat R45Key R45Value Unit String))) ->
          provisionsDisjointFrom {name = Nat} {key = R45Key} {value = R45Value} {world = Unit} {error = String}
            @{r45KeyEq} (MkCoeffectSpec [] distinct) rows = True
        visit [] = Refl
        visit (Bind name row :: rest) = visit rest
    free (MkComponent deps (MkCoeffectSpec (key :: keys) distinct) program) state = case key of _ impossible

    0 build : {first, stop : SystemState Nat R45Key R45Value Unit String} -> (actual : Transitions first stop) ->
      ((ordinal : Nat) -> LT ordinal (transitionCount actual) ->
        (root : Nat ** payload : Component R45Key R45Value Unit String **
          rawClosingActionAt Nat R45Key Unit String R45Value ordinal actual = Just (OInsert root Root payload))) ->
      (trail : AvailabilityTrace Nat R45Key Unit String R45Value actual **
        (rootCutCompatible Nat R45Key Unit String R45Value r45NameEq r45KeyEq component (transitionCount actual) trail = True,
         (earlier : Nat) -> LT earlier (transitionCount actual) ->
         rootCutCompatible Nat R45Key Unit String R45Value r45NameEq r45KeyEq component earlier trail = False))
    build (NoTransitions {state}) reads = (AvailabilityEnd state ** (free component state, impossibleEarlier))
      where
        0 impossibleEarlier : (earlier : Nat) -> LT earlier Z ->
          rootCutCompatible Nat R45Key Unit String R45Value r45NameEq r45KeyEq component earlier (AvailabilityEnd state) = False
        impossibleEarlier _ LTEZero impossible
    build (MoreTransitions {first} (Fired ne ke request tag checked) rest) reads =
      case build rest (\offset, within => reads (S offset) (LTESucc within)) of
        (trail ** (stillFree, noEarlier)) =>
          (AvailabilityStep first (Fired ne ke request tag checked) rest trail ** (stillFree, check trail noEarlier))
      where
        0 check : (trail : AvailabilityTrace Nat R45Key Unit String R45Value rest) ->
          ((earlier : Nat) -> LT earlier (transitionCount rest) ->
            rootCutCompatible Nat R45Key Unit String R45Value r45NameEq r45KeyEq component earlier trail = False) ->
          (earlier : Nat) -> LT earlier (S (transitionCount rest)) ->
          rootCutCompatible Nat R45Key Unit String R45Value r45NameEq r45KeyEq component earlier
            (AvailabilityStep first (Fired ne ke request tag checked) rest trail) = False
        check trail noEarlier Z within = case reads Z within of
          (root ** payload ** headRead) => rewrite justInjective headRead in rewrite free component first in Refl
        check trail noEarlier (S earlier) (LTESucc within) = noEarlier earlier within
