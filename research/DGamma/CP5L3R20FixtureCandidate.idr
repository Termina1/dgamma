module DGamma.CP5L3R20FixtureCandidate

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
import DGamma.CP5L3R18CrossedBirthCandidates
import Data.Fin
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Select an actual birth packet by its fixture role, not by an endpoint
||| row or historical image. Roles 0, 1, 2 denote Child1, Child2, Child3.
public export
0 l3r20FixtureCandidate : (side : Bool) -> Fin 3 ->
  L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor side)
l3r20FixtureCandidate side role = pick role (l3r18CrossedBirthCandidates side)
  where
    0 pick : Fin 3 ->
      ( L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor side),
        L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor side),
        L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor side) ) ->
      L3R18BirthCandidate l3r14CrossedProtocol (l3r15FixtureCursor side)
    pick FZ (one, _, _) = one
    pick (FS FZ) (_, two, _) = two
    pick (FS (FS FZ)) (_, _, three) = three
