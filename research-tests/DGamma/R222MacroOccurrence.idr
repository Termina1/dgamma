module DGamma.R222MacroOccurrence

import DGamma.CP3
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.R221PhysicalOccurrence
import DGamma.CP5ConfluenceRenamingCompositionSpike
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| The parent constructor is preserved; only its optional name is changed.
public export
macroRenameParent : {name : Type} -> (name -> name) -> Parent name -> Parent name
macroRenameParent f Root = Root
macroRenameParent f (ChildOf n) = ChildOf (f n)
