module DGamma.L2R54RootFourFrame

import Data.List
import Data.List.Elem
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R41ReleasePhase
import DGamma.L2R53Publisher

%default total
%unbound_implicits off

||| Root4's actual fresh cell survives the real following Root5 insertion.
||| No equality between the original and returned registries is assumed.
export
0 rootFourAtOrderedEnd : {released : Registry Nat Bool (\_ => Unit) Unit String} ->
  {word : List Nat} -> {end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] end ->
  lookupFiber @{fst fixtureDictionaries} 4 (registry end) =
    Just (freshFiber (publishingRoot True) Root)
rootFourAtOrderedEnd {end} route =
  onRootHead {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries}
    (\_ => Claim end) (releaseRootSuffix route)
    (\between, ranFour, rest => onRootHead {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries}
      (\_ => Claim end) rest
      (\last, ranFive, done => onRootsEnd {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries}
        (\final, _ => Claim final) done
        (trans (systemLocalUpdateForeign (fst fixtureDictionaries) 4 5 distinct between last
          (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries)
            (OInsert 5 Root (publishingRoot False)) between last OInsertTag
            (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
              (OInsert 5 Root (publishingRoot False)) between last OInsertTag ranFive)))
          (oInsertResultLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 4 Root
            (publishingRoot True) _ between OInsertTag
            (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
              (OInsert 4 Root (publishingRoot True)) _ between OInsertTag ranFour)))))
  where
    0 distinct : Not (the Nat 4 = 5)
    distinct Refl impossible

    Claim : SystemState Nat Bool (\_ => Unit) Unit String -> Type
    Claim state = lookupFiber @{fst fixtureDictionaries} 4 (registry state) =
      Just (freshFiber (publishingRoot True) Root)
