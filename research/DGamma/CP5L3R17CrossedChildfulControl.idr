module DGamma.CP5L3R17CrossedChildfulControl

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R15FixtureCursor
import DGamma.CP5L3R17AlignedBirth
import DGamma.CP5L3R17AlignedBirthComponent
import DGamma.CP5L3R17Birth
import DGamma.CP5L3R17ChildOneBirth
import DGamma.CP5L3R17CrossedChildOneAligned
import DGamma.CP5L3R17CrossedChildOneBits
import DGamma.CP5L3R17CrossedChildOneClean
import DGamma.CP5L3R17GeneratedBirth
import DGamma.CP5L3R17RelatedInactiveRows
import DGamma.CP5L3R17RetireInactiveBits
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| The real childful resident 1@2 is ordinarily related at identity. The
||| endpoint clause is built from native aligned births, the two suffix
||| frames and separately observed phase/retirement, not supplied as input.
public export
0 l3r17CrossedChildfulControl : (sideL, sideR : Bool) ->
  ( MaybeFiberRelatedBy {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void} identityNameBijection
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach sideL))))
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach sideR)))),
    hasChild {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach sideL))) = True,
    hasChild {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      @{the (DecEq Nat) %search} 1 (registry (DPair.fst (l3r7FixtureReach sideR))) = True )
l3r17CrossedChildfulControl sideL sideR = case l3r17CrossedChildOneClean sideL of
  (tableL ** exactL) => case l3r17CrossedChildOneClean sideR of
    (tableR ** exactR) =>
      ( l3r17RelatedInactiveRows identityNameBijection _ _
          (l3r7FixtureComponent 1) (l3r7FixtureComponent 1)
          (l3r17AlignedBirthComponent (l3r17CrossedChildOneAligned sideL sideR))
          (ChildOf 0) (ChildOf 0) (ChildrenRelated Refl) True tableL tableR exactL exactR,
        snd (l3r17CrossedChildOneBits sideL), snd (l3r17CrossedChildOneBits sideR) )
