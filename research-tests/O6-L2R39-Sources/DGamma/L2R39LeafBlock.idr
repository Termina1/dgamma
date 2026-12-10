module DGamma.L2R39LeafBlock

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.L2R35LeafSuffix
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Exclude an actor from a genuinely checked leaf lifespine. This reads
||| actual source actions, including each singleton Begin and Finish.
export
0 noOutsideLeafLife : {name, key, world, error : Type} -> {value : key -> Type} ->
  (ne : DecEq name) -> (ke : DecEq key) -> {0 roster : List name} ->
  {0 start, end : SystemState name key value world error} ->
  (who : name) -> (0 outside : Not (Elem who roster)) ->
  (life : EmptyLeafLife {name} {key} {world} {error} {value} ne ke roster start end) ->
  NoLifecycleBy who (leafLifeTrace ne ke life)
noOutsideLeafLife ne ke who outside LeafLifeDone = NoLifecycleByEnd
noOutsideLeafLife ne ke who outside (LeafLifeThen {later = actors} actor begins closes rest) =
  NoLifecycleByStep _ _ (\_, eq => apart eq)
    (NoLifecycleByStep _ _ (\_, eq => apart eq)
      (noOutsideLeafLife ne ke who (\p => outside (There p)) rest))
  where
    0 apart : Not (actor = who)
    apart eq = outside (replace {p = \n => Elem n (actor :: actors)} eq Here)
