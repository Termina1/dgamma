module DGamma.L2R72LocatePhysicalCut

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.L2R72PhysicalCut

%default total
%unbound_implicits off

||| Follow the requested ordinal through the real transitions and recover
||| the state from the indexed availability tape. Overrun is a typed result.
export
locatePhysicalCut : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 first, last : SystemState name key value world error} ->
  (run : Transitions first last) ->
  (trail : DGamma.CP3.AvailabilityTrace name key world error value run) ->
  (ordinal : Nat) -> Either (LT (transitionCount run) ordinal) (PhysicalCut run ordinal)
locatePhysicalCut NoTransitions (DGamma.CP3.AvailabilityEnd state) Z =
  Right (MkPhysicalCut state NoTransitions NoTransitions (DGamma.CP3.AvailabilityEnd state) Refl Refl)
locatePhysicalCut NoTransitions (DGamma.CP3.AvailabilityEnd state) (S k) = Left (LTESucc LTEZero)
locatePhysicalCut (MoreTransitions edge rest) (DGamma.CP3.AvailabilityStep state _ _ later) Z =
  Right (MkPhysicalCut state NoTransitions (MoreTransitions edge rest) (DGamma.CP3.AvailabilityStep state edge rest later) Refl Refl)
locatePhysicalCut (MoreTransitions _ tail) (DGamma.CP3.AvailabilityStep _ edge _ later) (S k) =
  case locatePhysicalCut tail later k of
    Left overrun => Left (LTESucc overrun)
    Right (MkPhysicalCut state front suffix cuts split count) =>
      Right (MkPhysicalCut state (MoreTransitions edge front) suffix cuts
        (cong (MoreTransitions edge) split) (cong S count))
