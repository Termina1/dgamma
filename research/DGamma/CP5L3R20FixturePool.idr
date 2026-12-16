module DGamma.CP5L3R20FixturePool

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
import DGamma.CP5L3R18BirthCandidate
import DGamma.CP5L3R20FixtureCandidate
import Data.Fin
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Deliberately not in birth order. The three entries are independently
||| authenticated by their native birth packets.
public export
0 l3r20FixturePool : (side : Bool) ->
  List (L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor side))
l3r20FixturePool side = [l3r20FixtureCandidate side (FS FZ),
  l3r20FixtureCandidate side (FS (FS FZ)), l3r20FixtureCandidate side FZ]
