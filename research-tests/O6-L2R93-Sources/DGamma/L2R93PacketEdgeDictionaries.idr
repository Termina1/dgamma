module DGamma.L2R93PacketEdgeDictionaries

import Decidable.Equality
import DGamma.Calculus

%default total
%unbound_implicits off

||| Read, do not replace or equate, the chosen Fired dictionaries.
public export
packetEdgeDictionaries : {0 a, b : SystemState Nat Bool (\_ => Unit) Unit String} ->
  Transition a b -> (DecEq Nat, DecEq Bool)
packetEdgeDictionaries (Fired ne ke _ _ _) = (ne, ke)
