module DGamma.CP5L3R20FixtureActivationPairs

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ChildOneBirth
import DGamma.CP5L3R17CrossedChildOneAligned
import DGamma.CP5L3R17CrossedExternalRoot
import DGamma.CP5L3R17ExternalBirth
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R20ActivationPair
import DGamma.CP5L3R20FixtureNativeOpenings
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Pair the roots' first openings via external ancestry, then Child1's
||| first openings via its genuine generated-birth ancestry. Neither
||| pairing reads any of the historical or current mapping functions.
public export
0 l3r20FixtureActivationPairs : (sideL, sideR : Bool) ->
  List (L3R20ActivationPair l3r14CrossedProtocol (l3r15FixtureCursor sideL) (l3r15FixtureCursor sideR))
l3r20FixtureActivationPairs sideL sideR = case l3r20FixtureNativeOpenings sideL of
  (rootL, childL) => case l3r20FixtureNativeOpenings sideR of
    (rootR, childR) =>
      [ MkL3R20ActivationPair 0 0 1 0 0 1 0 (l3r7FixtureComponent 0) (l3r7FixtureComponent 0)
        (L3R17BornExternal (l3r17CrossedExternalRoot sideL))
        (L3R17BornExternal (l3r17CrossedExternalRoot sideR)) rootL rootR
        (L3R17AlignExternal (l3r17CrossedExternalRoot sideL) (l3r17CrossedExternalRoot sideR)),
        MkL3R20ActivationPair 1 2 7 1 2 7 0 (l3r7FixtureComponent 1) (l3r7FixtureComponent 1)
        (L3R17BornGenerated (l3r17ChildOneBirth sideL))
        (L3R17BornGenerated (l3r17ChildOneBirth sideR)) childL childR
        (l3r17CrossedChildOneAligned sideL sideR) ]
