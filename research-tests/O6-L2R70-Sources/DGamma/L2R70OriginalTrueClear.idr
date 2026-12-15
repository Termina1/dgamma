module DGamma.L2R70OriginalTrueClear

import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher
import DGamma.L2R53ReadySource
import DGamma.L2R65OwnerArrival
import DGamma.L2R66CheckedRemoveRoster
import DGamma.L2R66CheckedRetireRoster
import DGamma.L2R66DeclarationRoster
import DGamma.L2R66OriginalDeclarations
import DGamma.L2R66PublicationRoster
import DGamma.L2R66RosterDisjoint
import DGamma.L2R66RosterErase

%default total
%unbound_implicits off

||| Native declaration clearance on the original branch. Read the actual
||| Retire and Remove inside this arrival, independently of the return.
export
0 originalTrueClear : (life : PublishedRootLife 5 False (publishingRootCut 2)) ->
  (arrived : OwnerArrival (pubEnd life) (pubCell life)) ->
  rosterDisjoint (snd fixtureDictionaries) [True]
    (declarationRoster {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
      (bindings (registry (afterOldRemove arrived)))) = True
originalTrueClear life arrived = trans (cong decide
  (trans (checkedRemoveRoster (fst fixtureDictionaries) (snd fixtureDictionaries) 4
    (afterOldRetire arrived) (afterOldRemove arrived) (oldRemoved arrived))
    (cong (rosterErase (fst fixtureDictionaries) 4)
      (trans (checkedRetireRoster (fst fixtureDictionaries) (snd fixtureDictionaries) 4
        (pubEnd life) (afterOldRetire arrived) (oldRetired arrived))
        (trans (publicationRoster life) originalDeclarations))))) Refl
  where
    decide : List (Nat, List Bool) -> Bool
    decide = rosterDisjoint (snd fixtureDictionaries) [True]
