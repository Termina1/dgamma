module DGamma.L2R42Anchor

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Executable finite provision intersection. Earliest matching key in
||| the held component's own ordered provision list wins; this order is
||| independent of the incidental enumeration of siblings.
public export
findSharedProvision : {key : Type} -> (ke : DecEq key) -> (held, root : List key) ->
  Maybe (Subset key (\shared => (Elem shared held, Elem shared root)))
findSharedProvision ke [] root = Nothing
findSharedProvision ke (first :: tail) root = case isElem @{ke} first root of
  Yes atRoot => Just (Element first (Here, atRoot))
  No _ => case findSharedProvision ke tail root of
    Nothing => Nothing
    Just (Element shared inBoth) => Just (Element shared (There (fst inBoth), snd inBoth))
