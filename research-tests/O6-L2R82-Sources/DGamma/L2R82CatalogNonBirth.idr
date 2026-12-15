module DGamma.L2R82CatalogNonBirth

import Data.List
import DGamma.Calculus
import DGamma.L2R5RootCatalog

%default total
%unbound_implicits off

||| A non-birth still consumes a physical tape slot, but no catalog slot.
||| This premise is necessary: two adjacent root births could change ranks.
export
0 catalogNonBirth : {name, key, world, error : Type} -> {value : key -> Type} ->
  (action : Action name key value world error) -> (offset : Nat) ->
  (rows : List (RootCatalogEntry name key world error value)) ->
  (0 nonBirth : (root : name) -> (comp : Component key value world error) ->
    Not (action = OInsert root Root comp)) -> rootCatalogStep offset action rows = rows
catalogNonBirth (OInsert root Root comp) offset rows nonBirth = void (nonBirth root comp Refl)
catalogNonBirth (OInsert child (ChildOf parent) comp) offset rows nonBirth = Refl
catalogNonBirth (ORetire actor) offset rows nonBirth = Refl
catalogNonBirth (ORemove actor) offset rows nonBirth = Refl
catalogNonBirth (LBegin actor) offset rows nonBirth = Refl
catalogNonBirth (LAdvance actor) offset rows nonBirth = Refl
catalogNonBirth (LDivert actor) offset rows nonBirth = Refl
catalogNonBirth (LUnload actor) offset rows nonBirth = Refl
catalogNonBirth (LLeave actor) offset rows nonBirth = Refl
