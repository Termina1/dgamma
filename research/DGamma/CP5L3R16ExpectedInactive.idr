module DGamma.CP5L3R16ExpectedInactive

import DGamma.Calculus
import DGamma.CP5L3R7FixtureComponents

%default total
%unbound_implicits off

||| Comparison format for the four resident rows, not a purported state.
public export
l3r16ExpectedInactive : Nat -> Maybe (Component Void (const Unit) Unit Void, Parent Nat, Bool, Bool)
l3r16ExpectedInactive Z = Just (l3r7FixtureComponent 0, Root, True, True)
l3r16ExpectedInactive (S Z) = Just (l3r7FixtureComponent 1, ChildOf 0, True, True)
l3r16ExpectedInactive (S (S Z)) = Just (l3r7FixtureComponent 2, ChildOf 0, True, True)
l3r16ExpectedInactive (S (S (S Z))) = Just (l3r7FixtureComponent 3, ChildOf 1, True, True)
l3r16ExpectedInactive (S (S (S (S _)))) = Nothing
