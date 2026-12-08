module DGamma.L2R25FourthBirth

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R2CheckedSnapshot
import DGamma.L2R2RetireInsert
import DGamma.L2R22TripleFixture
import Data.List
import Data.Maybe
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Genuine fourth native insertion with a new nonempty provision [3].
||| The target is produced by checked preservation, not a closed registry
||| equality or the independently produced old compact reference.
export
0 fourthCheckedBirth : CheckedSnapshotStep Nat Nat Unit String (\key => Unit) (fst triDictionaries) (snd triDictionaries)
  (OInsert 8 Root (triLeaf (Just 3))) (triState 10) OInsertTag
  (MkRuntimeSnapshot () (Bind 8 (freshFiber (triLeaf (Just 3)) Root) :: bindings (registry (triState 10))))
fourthCheckedBirth = checkedRootInsert (fst triDictionaries) (snd triDictionaries) 8 (triLeaf (Just 3)) ()
  (registry (triState 10)) Refl Refl
  (checkedActionTargetValid (fst triDictionaries) (snd triDictionaries) (OInsert 7 Root (triLeaf (Just 2)))
    (triState 9) (triState 10) OInsertTag (gRoot7 triChecks))
