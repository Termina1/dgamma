module DGamma.CP5L3R14VoidKeyProtocol

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R14RankGraph
import DGamma.CP5L3R14RankGraphEdge
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14TagSignature
import Data.Nat

%default total
%unbound_implicits off

||| Build an executable finite-table protocol. Yield precedence is checked
||| by the graph; capability precedence cannot occur at a Void key.
public export
l3r14VoidKeyProtocol : {world, error : Type} -> {value : Void -> Type} ->
  (rows : List (List (Maybe Nat), Nat)) ->
  (catalog : Nat -> Maybe (Component Void value world error)) ->
  (0 graph : L3R14RankGraph rows catalog) -> RegistrationProtocol Void value world error
l3r14VoidKeyProtocol rows catalog graph = MkRegistrationProtocol
  catalog (\component => l3r14SignatureRank rows (l3r14TagSignature component))
  (l3r14RankGraphEdge rows catalog graph)
  (\_, _, _, _, _, _, key, _, _ => absurd key)
