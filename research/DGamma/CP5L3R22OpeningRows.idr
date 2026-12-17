module DGamma.CP5L3R22OpeningRows

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22ParentOpening
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Every activation row at the actual scanner cut carries its last native
||| Begin provenance. Uniqueness is internal scanner capital, not a condition
||| on how many times a parent generation may Begin over its whole lifetime.
public export
record L3R22OpeningRows
  {name, key, world, error : Type} {value : key -> Type}
  (nameEq : DecEq name)
  {initial, current, finalState : SystemState name key value world error}
  (whole : Transitions initial finalState) (rest : Transitions current finalState)
  (index : RegistrationIndexState name) where
  constructor MkL3R22OpeningRows
  0 uniqueOpeningKeys : UniqueKeys (map fst (indexedParentActivations index))
  0 authenticateOpeningRow : (query : name) -> (activation : RegistrationActivation name) ->
    Elem (query, activation) (indexedParentActivations index) ->
    L3R22ParentOpening nameEq query activation whole rest index
