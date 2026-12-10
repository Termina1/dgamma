module DGamma.L2R38SharedHistory

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R23ChainWord
import DGamma.L2R33RegistrationPrefix
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R35LeafSuffix
import DGamma.L2R35TailDiscipline
import Data.List
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| The changed tail is a physical suffix of this exact shared stem,
||| with no generated registration. Its re-association is owned here.
public export
record SharedNoChildFrame {0 start, cut, end : SystemState Nat Bool (\key => Unit) Unit String}
  (0 shared : Transitions start cut) (0 full : Transitions start end) where
  constructor MkSharedNoChildFrame
  changedTail : Transitions cut end
  0 sharedSplit : appendTransitions shared changedTail = full
  0 changedTailChildFree : All (\a => nonChildInsert a = True) (chainWord changedTail)
