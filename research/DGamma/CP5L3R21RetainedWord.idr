module DGamma.CP5L3R21RetainedWord

import DGamma.Calculus
import DGamma.CP5L3R7FixtureComponents
import Data.List

%default total
%unbound_implicits off

||| Same two external root inputs. Move the entire independent Root4 load
||| across Root0's load; Root0 issues one retained generated registration.
||| The generated raw names differ, so activation pairing cannot use them.
public export
l3r21RetainedWord : Bool -> List (Action Nat Void (const Unit) Unit Void)
l3r21RetainedWord side =
  [OInsert 0 Root (l3r7FixtureComponent 1), OInsert 4 Root (l3r7FixtureComponent 2)] ++
  case side of
    False => rootLoad 1 ++ foreignLoad ++ childLoad 1
    True => foreignLoad ++ rootLoad 2 ++ childLoad 2
  where
    rootLoad : Nat -> List (Action Nat Void (const Unit) Unit Void)
    rootLoad child = [LBegin 0, OInsert child (ChildOf 0) (l3r7FixtureComponent 3), LAdvance 0, LAdvance 0]

    foreignLoad : List (Action Nat Void (const Unit) Unit Void)
    foreignLoad = [LBegin 4, LAdvance 4, LAdvance 4]

    childLoad : Nat -> List (Action Nat Void (const Unit) Unit Void)
    childLoad child = [LBegin child, LAdvance child]
