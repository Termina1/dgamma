module DGamma.CP5L3R14CrossedCatalog

import DGamma.Calculus
import DGamma.CP5L3R7FixtureComponents

%default total
%unbound_implicits off

public export
l3r14CrossedCatalog : Nat -> Maybe (Component Void (const Unit) Unit Void)
l3r14CrossedCatalog 0 = Just (l3r7FixtureComponent 1)
l3r14CrossedCatalog 1 = Just (l3r7FixtureComponent 2)
l3r14CrossedCatalog 2 = Just (l3r7FixtureComponent 3)
l3r14CrossedCatalog _ = Nothing
