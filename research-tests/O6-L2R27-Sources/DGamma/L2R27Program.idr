module DGamma.L2R27Program

import Builtin
import Prelude.Types
import Prelude.Basics
import Prelude.Interfaces
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R16AnchorStates
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Exact dependency-free callback at the selected program counter. Its
||| tagged request is interpreted by the deterministic two-entry host below.
public export
registeredStep : Nat -> StepEffect Bool (\key => Unit) Unit String [] (MkCoeffectSpec [] UniqueNil)
registeredStep tag = MkStepEffect (Just tag) (\_, local => Right (local, id)) witness
  where
    0 witness : {auto keyEq : DecEq Bool} ->
      (caps : DepValues Bool (\key => Unit) []) ->
      (before, after : LocalState Bool (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil)) ->
      (undo : LocalState Bool (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil) ->
        LocalState Bool (\key => Unit) Unit (MkCoeffectSpec [] UniqueNil)) ->
      Right {a = String} (before, id) = Right (after, undo) ->
      normalizeLocal (MkCoeffectSpec [] UniqueNil) before = before ->
      undo (normalizeLocal (MkCoeffectSpec [] UniqueNil) after) = before
    witness caps before _ _ Refl canonical = canonical

||| A finite host program: first yield True, execute that step (LIter),
||| then yield False and execute the second step (LFinish).
public export
registeredParent : Component Bool (\key => Unit) Unit String
registeredParent = MkComponent (MkCoeffectSpec [] UniqueNil) (MkCoeffectSpec [] UniqueNil)
  [registeredStep 0, registeredStep 1]

||| Only two supported tags, each naming a distinct actual declaration.
public export
registeredCatalog : Nat -> Maybe (Component Bool (\key => Unit) Unit String)
registeredCatalog 0 = Just (anchorComponent True)
registeredCatalog 1 = Just (anchorComponent False)
registeredCatalog (S (S other)) = Nothing
