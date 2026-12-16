module DGamma.CP5L3R7FixtureComponents

import DGamma.Calculus
import DGamma.Coeffects
import Decidable.Equality

%default total
%unbound_implicits off

||| Root 0 yields the two different sibling components, 1 and 2, at
||| consecutive native iterator stages. Component 1 can yield grandchild 3.
||| Components have no dependencies or provisions; their actual callbacks and
||| actual inverses are total identity on the confined local effect state.
public export
l3r7FixtureComponent : Nat -> Component Void (const Unit) Unit Void
l3r7FixtureComponent actor = MkComponent emptySpec emptySpec (program actor)
  where
    noop : Maybe Nat -> StepEffect Void (const Unit) Unit Void [] emptySpec
    noop tag = MkStepEffect tag
      (\NoDepValues, before => Right (before, id))
      (\NoDepValues, before, after, inverse, returned, canonical =>
        replace {p = \outcome => case outcome of
          Left _ => Unit
          Right (next, undo) => undo (normalizeLocal emptySpec next) = before}
          returned canonical)

    program : Nat -> List (StepEffect Void (const Unit) Unit Void [] emptySpec)
    program 0 = [noop (Just 0), noop (Just 1), noop Nothing]
    program 1 = [noop (Just 2), noop Nothing]
    program 2 = [noop Nothing]
    program _ = []
