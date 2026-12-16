module DGamma.CP5L3R20NativeOpening

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R20PriorOpenings
import Decidable.Equality

%default total
%unbound_implicits off

||| A successful Begin on the actual original tape, at a stamped cut.
||| `episode` counts earlier openings of that same generation, not all
||| Begin actions and not just the raw parent name.
public export
record L3R20NativeOpening
  {nameEq : DecEq Nat} {keyEq : DecEq Void}
  {ops : List (Action Nat Void (const Unit) Unit Void)}
  {end : SystemState Nat Void (const Unit) Unit Void}
  (origin : L3R15Cursor nameEq keyEq ops end)
  (owner, birth, opening, episode : Nat) where
  constructor MkL3R20NativeOpening
  0 remaining : List (Action Nat Void (const Unit) Unit Void)
  0 beforeCut : L3R15Cursor nameEq keyEq (LBegin owner :: remaining) end
  0 liveAtOpening : GenerationEnvironment Nat
  0 openingPrefix : L3R17CursorPrefix origin opening liveAtOpening beforeCut
  0 exactOwnerBirth : lookupCurrentGeneration @{nameEq} owner liveAtOpening =
    Just (MkRegistrationGeneration owner birth)
  0 exactEpisode : l3r20PriorOpenings (MkRegistrationGeneration owner birth) openingPrefix = episode
