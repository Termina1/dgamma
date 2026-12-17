module DGamma.CP5L3R20FixtureLedgerReadback

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R20ActivationLedgers
import DGamma.CP5L3R20ActivationPair
import DGamma.CP5L3R20FixtureActivationPairs
import DGamma.CP5L3R20FixtureNativeOpenings
import DGamma.CP5L3R20NativeOpening
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read back the two generated ledgers. Equal physical coordinates are
||| an observation of these tapes, not the rule assigning their classes.
public export
0 l3r20FixtureLedgerReadback : (sideL, sideR : Bool) ->
  l3r20ActivationLedgers (l3r20FixtureActivationPairs sideL sideR) =
    ([(0, 0, 1, 0), (1, 2, 7, 1)], [(0, 0, 1, 0), (1, 2, 7, 1)])
l3r20FixtureLedgerReadback _ _ = Refl
