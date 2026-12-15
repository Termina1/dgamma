module DGamma.L2R75PacketPrimitiveFactorizationObligation

import Data.Fin
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72RestoredPassage
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75PacketPrimitiveFactorization

%default total
%unbound_implicits off

||| Unconditional primitive factorization *within the admitted macro
||| domain*: no independently supplied middle state, middle scan, adjacent
||| square, per-leg endpoint equality, or per-leg decrease is a premise.
||| This specifies the remaining producer. There is no inhabitant here.
public export
PacketPrimitiveFactorizationObligation : Type
PacketPrimitiveFactorizationObligation =
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  (actual : RestoredPassage run root comp newEnd) -> (admitted : AnchoredPacketMacro actual) ->
  PacketPrimitiveFactorization actual admitted
