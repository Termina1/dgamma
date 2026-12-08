module DGamma.L2R24SingletonFixture

import Builtin
import Prelude.Basics
import Prelude.Interfaces
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R24SingletonFinish
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Equality.Core

%default total
%unbound_implicits off

||| Insert a fresh neutral Root5 at the actual R21 pending singleton
||| Finish, after its licensed Child3 insertion. No world change here.
public export
observingBeforeFinishWithRoot : SystemState Nat Bool ProgramValue Bool String
observingBeforeFinishWithRoot = MkSystemState False
  (insertBinding @{fst fixtureDictionaries} 5 (freshFiber (programLeaf Nothing) Root)
    (registry (programState False 4)) Refl)
