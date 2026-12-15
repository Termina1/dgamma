module DGamma.L2R82FinishWithStructuralRank

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.L2R72RestoredPassage
import DGamma.L2R75AnchoredPacketMacro
import DGamma.L2R75PacketPrimitiveFactorization
import DGamma.L2R79FirstFourPacketLegs
import DGamma.L2R80AssembleYieldFactorization
import DGamma.L2R82YieldStructuralRank

%default total
%unbound_implicits off

||| Factorize after the four supplied successful legs. The fifth rank is
||| constructed, not checked; the admitted full endpoint phases and prior
||| operational/replay evidence remain inputs. This is a restricted twin,
||| not an inhabitant of PacketPrimitiveFactorizationObligation.
export
finishWithStructuralRank :
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String} ->
  {run : Transitions first oldEnd} -> {root : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
  {actual : RestoredPassage run root comp newEnd} -> (0 admitted : AnchoredPacketMacro actual) ->
  (completed : FirstFourPacketLegs actual) -> PacketPrimitiveFactorization actual admitted
finishWithStructuralRank admitted completed = assembleYieldFactorization admitted completed (yieldStructuralRank admitted completed)
