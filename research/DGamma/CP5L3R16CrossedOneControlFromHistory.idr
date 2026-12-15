module DGamma.CP5L3R16CrossedOneControlFromHistory

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R12RawDiscardIndex
import DGamma.CP5L3R16CrossedInactiveReadback
import DGamma.CP5L3R16CrossedOneHistoricalMatch
import DGamma.CP5L3R16ExpectedInactive
import DGamma.CP5L3R16MatchedInactiveControls
import DGamma.CP5L3R16ReadCleanInactive
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Positive control for the missing childful row: actual birth data at
||| identity plus separately observed ordinary endpoint fields suffices.
||| No surviving-history arm, table equality or A9 is used.
public export
0 l3r16CrossedOneControlFromHistory : (sideL, sideR : Bool) ->
  MaybeFiberRelatedBy identityNameBijection
    (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach sideL))))
    (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach sideR))))
l3r16CrossedOneControlFromHistory sideL sideR = case l3r16ReadCleanInactive
  (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach sideL))))
  (l3r7FixtureComponent 1) (ChildOf 0) True (l3r16CrossedInactiveReadback sideL 1) of
    (tableL ** exactL) => case l3r16ReadCleanInactive
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach sideR))))
      (l3r7FixtureComponent 1) (ChildOf 0) True (l3r16CrossedInactiveReadback sideR 1) of
        (tableR ** exactR) => replace {p = \row => MaybeFiberRelatedBy identityNameBijection row
            (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach sideR))))} (sym exactL)
          (replace {p = MaybeFiberRelatedBy identityNameBijection
              (Just (MkFiber (l3r7FixtureComponent 1) (ChildOf 0) True tableL (Inactive Nothing)))} (sym exactR)
            (RenamedPresent (l3r16MatchedInactiveControls identityNameBijection
              (l3r16CrossedOneHistoricalMatch sideL sideR) Refl Refl Refl True True Refl tableL tableR)))
