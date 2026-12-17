module DGamma.L2R71ScannerForcingReason

import Data.DPair
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R3ForcedClosure
import DGamma.L2R5RootCatalog
import DGamma.L2R6ForcedScan
import DGamma.L2R7Classifier

%default total
%unbound_implicits off

||| Prefer the physical root's own scanner key hit if it has one. Only
||| when it does not, extract a strict earlier genuine key seed from the
||| least-closure derivation. Neither case grants a production release license.
export
0 scannerForcingReason : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {run : Transitions first last} ->
  (ne : DecEq name) -> (ke : DecEq key) ->
  (trail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace name key world error value run) ->
  (at : Nat) -> (0 forced : ForcedOnTrace ne ke trail at) ->
  Either (keyForcedOrdinal ne ke trail at = True)
    (keyForcedOrdinal ne ke trail at = False,
     (seed : Nat ** (Elem seed (map catalogOrdinal (scanRootCatalog 0 trail)),
       keyForcedOrdinal ne ke trail seed = True, LT seed at)))
scannerForcingReason ne ke trail at forced = see (keyForcedOrdinal ne ke trail at) Refl
  where
    0 strict : (a, b : Nat) -> (0 bounded : LTE a b) -> (0 distinct : Not (a = b)) -> LT a b
    strict Z Z LTEZero distinct = void (distinct Refl)
    strict Z (S later) LTEZero distinct = LTESucc LTEZero
    strict (S earlier) Z bounded distinct = absurd bounded
    strict (S earlier) (S later) (LTESucc bounded) distinct =
      LTESucc (strict earlier later bounded (\same => distinct (cong S same)))

    0 see : (flag : Bool) -> (0 read : keyForcedOrdinal ne ke trail at = flag) ->
      Either (keyForcedOrdinal ne ke trail at = True)
        (keyForcedOrdinal ne ke trail at = False,
         (seed : Nat ** (Elem seed (map catalogOrdinal (scanRootCatalog 0 trail)),
           keyForcedOrdinal ne ke trail seed = True, LT seed at)))
    see True read = Left read
    see False read = case forcedSeedBasis forced of
      MkForcedSeedBasis seed member hit bounded => Right (read,
        (seed ** (member, hit, strict seed at bounded (\same =>
          clash (trans (sym read) (trans (sym (cong (keyForcedOrdinal ne ke trail) same)) hit))))))
      where
        0 clash : False = True -> Void
        clash Refl impossible
