module DGamma.L2R70OriginalSupportPath

import DGamma.CP3
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R70OriginalEndpointRows
import DGamma.L2R70OriginalRowShape
import DGamma.L2R70OriginalSupportEdge
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Both possible edge targets are different from both possible edge
||| sources. There is no longer support path hidden through another row.
export
0 originalSupportPath : {state : SystemState Nat Bool (\_ => Unit) Unit String} -> (rows : OriginalEndpointRows state) ->
  {lower, upper : Nat} -> SupportPath (fst fixtureDictionaries) state lower upper ->
  Either (lower = 0, upper = 3) (lower = 5, upper = 6)
originalSupportPath rows (SupportPathOne edge) = originalSupportEdge rows edge
originalSupportPath {state} rows (SupportPathMore edge rest) =
  case originalSupportEdge rows edge of
    Left (_, three) => case starts rest of
      Left zero => void (threeZero (trans (sym three) zero))
      Right five => void (threeFive (trans (sym three) five))
    Right (_, six) => case starts rest of
      Left zero => void (sixZero (trans (sym six) zero))
      Right five => void (sixFive (trans (sym six) five))
  where
    0 sourceOf : {from, to : Nat} -> SupportEdge (fst fixtureDictionaries) state from to -> Either (from = 0) (from = 5)
    sourceOf first = case originalSupportEdge rows first of
      Left (exact, _) => Left exact
      Right (exact, _) => Right exact

    0 starts : {from, to : Nat} -> SupportPath (fst fixtureDictionaries) state from to -> Either (from = 0) (from = 5)
    starts (SupportPathOne first) = sourceOf first
    starts (SupportPathMore first _) = sourceOf first

    0 threeZero : Not (the Nat 3 = 0)
    threeZero Refl impossible

    0 threeFive : Not (the Nat 3 = 5)
    threeFive Refl impossible

    0 sixZero : Not (the Nat 6 = 0)
    sixZero Refl impossible

    0 sixFive : Not (the Nat 6 = 5)
    sixFive Refl impossible
