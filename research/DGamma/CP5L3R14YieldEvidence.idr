module DGamma.CP5L3R14YieldEvidence

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import Data.List.Elem

%default total
%unbound_implicits off

||| Evidence about an observed parent cell. The source must be the current
||| actual head AND a member of its immutable program, not merely tag-equal.
public export
L3R14YieldEvidence : {name, key, world, error : Type} -> {value : key -> Type} ->
  RegistrationProtocol key value world error -> Component key value world error ->
  Maybe (Fiber name key value world error) -> Type
L3R14YieldEvidence protocol child (Just (MkFiber component role flag table (Reloading (step :: rest) acc view))) =
  ( Elem step (componentProgram component),
    (parentRank : Nat ** registrationRank protocol component = Just parentRank),
    (childRank : Nat ** registrationRank protocol child = Just childRank),
    (tag : Nat ** (registrationYieldTag step = Just tag, registrationCatalog protocol tag = Just child)))
L3R14YieldEvidence protocol child _ = Void
