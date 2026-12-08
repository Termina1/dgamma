module DGamma.L2R25AnchorInitialization

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.L2R24SourcePremises
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R19Root5Passage
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Literal construction order of the old seeded registry. These are
||| candidate snapshots, not yet proof that the four actions can fire.
public export
initializerState : Nat -> SystemState Nat Bool (\key => Unit) Unit String
initializerState 0 = MkSystemState () emptyContext
initializerState 1 = MkSystemState ()
  (insertBinding @{fst fixtureDictionaries} 0 (freshFiber (smallComponent False) Root) emptyContext Refl)
initializerState 2 = MkSystemState ()
  (insertBinding @{fst fixtureDictionaries} 3 (freshFiber (smallComponent False) (ChildOf 0)) (insertBinding @{fst fixtureDictionaries} 0 (freshFiber (smallComponent False) Root) emptyContext Refl) Refl)
initializerState 3 = MkSystemState ()
  (insertBinding @{fst fixtureDictionaries} 2 (freshFiber (anchorComponent False) (ChildOf 0)) (insertBinding @{fst fixtureDictionaries} 3 (freshFiber (smallComponent False) (ChildOf 0))
    (insertBinding @{fst fixtureDictionaries} 0 (freshFiber (smallComponent False) Root) emptyContext Refl) Refl) Refl)
initializerState _ = anchorState 0

export
0 rawInitRoot : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
  (OInsert 0 Root (smallComponent False)) (initializerState 0) = Just (OInsertTag, initializerState 1)
rawInitRoot = Refl

export
0 rawInitChild3 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
  (OInsert 3 (ChildOf 0) (smallComponent False)) (initializerState 1) = Just (OInsertTag, initializerState 2)
rawInitChild3 = Refl

export
0 rawInitChild2 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
  (OInsert 2 (ChildOf 0) (anchorComponent False)) (initializerState 2) = Just (OInsertTag, initializerState 3)
rawInitChild2 = Refl

export
0 rawInitChild1 : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
  (OInsert 1 (ChildOf 0) (anchorComponent True)) (initializerState 3) = Just (OInsertTag, anchorState 0)
rawInitChild1 = Refl
