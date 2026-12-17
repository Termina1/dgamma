module DGamma.CP5L3R14ObservedBirthEvidence

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R14YieldEvidence
import Data.Maybe

%default total
%unbound_implicits off

||| Evidence on the already observed row, not a simultaneous reduction of
||| proof-bearing native tape and type-level list.
public export
L3R14ObservedBirthEvidence : {name, key, world, error : Type} -> {value : key -> Type} ->
  RegistrationProtocol key value world error ->
  Maybe (Action name key value world error, Maybe (Fiber name key value world error), Maybe Nat) -> Type
L3R14ObservedBirthEvidence protocol (Just (OInsert child Root component, _, _)) =
  (rank : Nat ** registrationRank protocol component = Just rank)
L3R14ObservedBirthEvidence protocol (Just (OInsert child (ChildOf parent) component, found, retirement)) =
  (L3R14YieldEvidence protocol component found, isJust retirement = True)
L3R14ObservedBirthEvidence protocol _ = ()
