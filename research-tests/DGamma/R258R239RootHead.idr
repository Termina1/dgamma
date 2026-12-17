module DGamma.R258R239RootHead

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.R239SourceTail
import DGamma.R240OriginalRootBegin
import DGamma.R258ClassifyForcedHead
import DGamma.R258ForcedHead
import Decidable.Equality

%default total
%unbound_implicits off

||| Use the R239 family's actual ordered grammar, not an OInsert label in
||| isolation. This is the exact original checked root following its owner core.
public export
0 r258R239RootHead :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {owner, actor, root : name} ->
  {component : Component key value world error} ->
  (input : R239SourceTail name key world error value nameEq keyEq owner actor root component) ->
  R258ForcedHead nameEq owner (MoreTransitions (sourceCoreHead input) (sourceCoreTail input)) []
    (r240SourceRoot input) NoTransitions
r258R239RootHead input = r258ClassifyForcedHead (sourceForced input)
