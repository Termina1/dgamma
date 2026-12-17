module DGamma.R254LifeByApprove

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R254LifeBy
import DGamma.R254LifeByVerdict
import Decidable.Equality

%default total
%unbound_implicits off

||| Supply the exact positive flag from genuine lifecycle and owner facts.
public export
0 r254LifeByApprove :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (eq : DecEq name) -> (actor : name) -> (label : Action name key value world error) ->
  (isLifecycleAction label = True, actionOwner label = actor) -> r254LifeBy eq actor label = True
r254LifeByApprove eq actor label (life, owner) = case r254LifeByVerdict eq actor label of
  Left (_, approved) => approved
  Right (refused, _) => void (refused life owner)
