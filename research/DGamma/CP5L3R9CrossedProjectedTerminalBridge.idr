module DGamma.CP5L3R9CrossedProjectedTerminalBridge

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R9CrossedProjectedReplay
import DGamma.CP5L3R9CrossedReplayWord
import DGamma.Core
import DGamma.Metatheory
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine all-name controls, ambient and every table lookup under the
||| proposed name map, on the two native terminal projections. These are
||| stronger than comparing only their key lists, but the terminals are not
||| identified with the outputs of the frozen canonical producer.
export
0 l3r9CrossedProjectedTerminalBridge :
  SystemEquivalentByRenaming Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (fst l3r7SiblingRenamings)
    (DPair.fst (l3r9CrossedProjectedReplay True False)) (DPair.fst (l3r9CrossedProjectedReplay True True))
l3r9CrossedProjectedTerminalBridge = MkSystemEquivalentByRenaming Refl (\_, k => absurd k) everyControl
  where
    0 everyControl : (actor : Nat) -> MaybeFiberRelatedBy (fst l3r7SiblingRenamings)
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} actor (registry (DPair.fst (l3r9CrossedProjectedReplay True False))))
      (lookupFiber {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} (renameForward (fst l3r7SiblingRenamings) actor)
        (registry (DPair.fst (l3r9CrossedProjectedReplay True True))))
    everyControl Z = RenamedPresent (RenamedFibers Root Root True True emptyOwned emptyOwned
      (Inactive Nothing) (Inactive Nothing) RootsRelated Refl (RenamedInactive Refl))
    everyControl (S Z) = RenamedAbsent
    everyControl (S (S Z)) = RenamedAbsent
    everyControl (S (S (S _))) = RenamedAbsent
