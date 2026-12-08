module DGamma.L2R33RegistrationPrefix

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R23ChainWord
import DGamma.L2R32LocatedWord
import Data.List
import Data.List.Quantifiers
import Data.Maybe

%default total
%unbound_implicits off

||| Root insertion is intentionally allowed; this forbids only child births.
public export
nonChildInsert : {name, key, world, error : Type} -> {value : key -> Type} ->
  Action name key value world error -> Bool
nonChildInsert (OInsert _ (ChildOf _) _) = False
nonChildInsert _ = True
