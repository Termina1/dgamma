module DGamma.L2R33OriginalOrder

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Native
import DGamma.L2R27Program
import DGamma.L2R29Occupancy
import DGamma.L2R32OriginalSupport
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

||| Computation of the least support at the real R27 endpoint. Inactive
||| freshly inserted roots can be supported: they are not discarded here.
public export
0 registeredSupportSet : supportSet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (registeredState 12) = [0,4,5]
registeredSupportSet = Refl
