module DGamma.L2R64ReleaseEndValid

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R34Native
import DGamma.L2R34Release
import DGamma.L2R41ReleasePhase

%default total
%unbound_implicits off

||| Take validity from the target of the actual checked second Remove.
||| No reduction of the full registry validity checker on cut 12 is used.
export
0 releaseEndValid : registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} (siblingState 12) = True
releaseEndValid = peel siblingOriginalRoute
  where
    ne : DecEq Nat
    ne = fst fixtureDictionaries

    ke : DecEq Bool
    ke = snd fixtureDictionaries

    0 peel : {source : Registry Nat Bool (\_ => Unit) Unit String} ->
      {roots : List (Nat, Component Bool (\_ => Unit) Unit String)} ->
      {end : SystemState Nat Bool (\_ => Unit) Unit String} ->
      ReleaseRoute ne ke () source [1,2] roots end ->
      registryWellFormed @{ne} @{ke}
        (the (SystemState Nat Bool (\_ => Unit) Unit String)
          (MkSystemState () (deleteBinding @{ne} 2 (deleteBinding @{ne} 1 source)))) = True
    peel {source} route = onReleaseHead (\_ => registryWellFormed @{ne} @{ke}
      (the (SystemState Nat Bool (\_ => Unit) Unit String)
        (MkSystemState () (deleteBinding @{ne} 2 (deleteBinding @{ne} 1 source)))) = True)
      route (\_, tail => onReleaseHead (\_ => registryWellFormed @{ne} @{ke}
        (the (SystemState Nat Bool (\_ => Unit) Unit String)
          (MkSystemState () (deleteBinding @{ne} 2 (deleteBinding @{ne} 1 source)))) = True)
        tail (\checked, _ => checkedActionTargetValid ne ke (ORemove 2)
          (MkSystemState () (deleteBinding @{ne} 1 source))
          (MkSystemState () (deleteBinding @{ne} 2 (deleteBinding @{ne} 1 source))) ORemoveTag checked))
