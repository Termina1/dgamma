module DGamma.L2R65FreshProtocol

import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R16AnchorStates
import DGamma.L2R65FreshRanks
import DGamma.L2R65EmitterRank
import DGamma.L2R65DependencyRank

%default total
%unbound_implicits off

||| Research-only protocol for the new path. Both universally quantified
||| rank laws are checked, but this catalog does not recertify old yields.
public export
freshProtocol : RegistrationProtocol Bool (\_ => Unit) Unit String
freshProtocol = MkRegistrationProtocol catalog freshRank
  (\parent, child, step, tag, p, c, inProgram, pRank, cRank, tagged, picked =>
    increase parent child step tag p c inProgram pRank cRank tagged picked)
  (\provider, consumer, p, c, pRank, cRank, k, supplied, needed =>
    freshDependencyIncreases provider consumer p c pRank cRank k supplied needed)
  where
    catalog : Nat -> Maybe (Component Bool (\_ => Unit) Unit String)
    catalog tag = if tag == 9 then Just (anchorComponent True) else Nothing

    0 childIsLeaf : (tag : Nat) -> (child : Component Bool (\_ => Unit) Unit String) ->
      (0 found : catalog tag = Just child) -> freshRank child = Just 2
    childIsLeaf tag child found = observe (tag == 9) Refl
      where
        0 observe : (seen : Bool) -> (0 read : (tag == 9) = seen) -> freshRank child = Just 2
        observe False read = absurd (nothingIsNotJust (trans (sym (rejected read)) found))
          where
            0 rejected : (0 exact : (tag == 9) = False) -> catalog tag = Nothing
            rejected exact = rewrite exact in Refl
        observe True read = cong freshRank (sym (justInjective (trans (sym (accepted read)) found)))
          where
            0 accepted : (0 exact : (tag == 9) = True) -> catalog tag = Just (anchorComponent True)
            accepted exact = rewrite exact in Refl

    0 increase : (parent, child : Component Bool (\_ => Unit) Unit String) ->
      (step : StepEffect Bool (\_ => Unit) Unit String (dependencies (componentDependencies parent)) (componentProvisions parent)) ->
      (tag, p, c : Nat) -> (0 inProgram : Elem step (componentProgram parent)) ->
      (0 pRank : freshRank parent = Just p) -> (0 cRank : freshRank child = Just c) ->
      (0 tagged : registrationYieldTag step = Just tag) -> (0 picked : catalog tag = Just child) -> LT p c
    increase parent child step tag p c inProgram pRank cRank tagged picked =
      replace {p = \r => LT p r} (justInjective (trans (sym (childIsLeaf tag child picked)) cRank))
        (freshEmitterBelow parent step p inProgram pRank)
