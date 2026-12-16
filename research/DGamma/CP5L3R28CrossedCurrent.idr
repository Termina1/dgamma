module DGamma.CP5L3R28CrossedCurrent

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11CrossedMapFixesLiveRoots
import DGamma.CP5L3R28BackwardCurrent
import DGamma.CP5L3R28CrossedRegistration
import DGamma.CP5L3R28ForwardCurrent
import DGamma.CP5L3R28RightReach
import DGamma.CP5L3R28RightRootsFixed
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Input coupling relates current generation stamps, not equality of the
||| components at those stamps. Left 1 remains coupled to right 2 here.
public export
0 l3r28CrossedCurrent : CurrentEndpointRenaming (the (DecEq Nat) %search) (the (DecEq Void) %search)
  (snd l3r7SiblingRenamings) (DPair.fst (DPair.snd (l3r7FixtureReach False)))
  (DPair.fst (DPair.snd l3r28RightReach)) l3r28CrossedRegistration
l3r28CrossedCurrent = MkCurrentEndpointRenaming (fst l3r7SiblingRenamings)
  (\actor, cell, found, rooted => fst (l3r11CrossedMapFixesLiveRoots False actor cell found rooted))
  l3r28RightRootsFixed l3r28ForwardCurrent
  (\actor, stamp, found => Right (l3r28BackwardCurrent actor stamp found))
