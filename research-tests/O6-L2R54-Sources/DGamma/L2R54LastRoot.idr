module DGamma.L2R54LastRoot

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

||| Inspect the last actual OInsert of this ordered two-root route. The
||| release word and returned final registry are not compared to any fixture.
export
0 lastPublisherInsertion : {released : Registry Nat Bool (\_ => Unit) Unit String} ->
  {word : List Nat} -> {end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] end ->
  (lookupFiber @{fst fixtureDictionaries} 5 (registry end) =
    Just (freshFiber (publishingRoot False) Root),
   registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} end = True)
lastPublisherInsertion {end} route =
  onRootHead {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries}
    (\_ => Claim end) (releaseRootSuffix route)
    (\between, _, rest => onRootHead {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries}
      (\_ => Claim end) rest
      (\last, checked, done => onRootsEnd {ne = fst fixtureDictionaries} {ke = snd fixtureDictionaries}
        (\final, _ => Claim final) done
        (oInsertResultLookup (fst fixtureDictionaries) (snd fixtureDictionaries) 5 Root
           (publishingRoot False) between last OInsertTag
           (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
             (OInsert 5 Root (publishingRoot False)) between last OInsertTag checked),
         checkedActionTargetValid (fst fixtureDictionaries) (snd fixtureDictionaries)
           (OInsert 5 Root (publishingRoot False)) between last OInsertTag checked)))
  where
    Claim : SystemState Nat Bool (\_ => Unit) Unit String -> Type
    Claim state =
      (lookupFiber @{fst fixtureDictionaries} 5 (registry state) =
        Just (freshFiber (publishingRoot False) Root),
       registryWellFormed @{fst fixtureDictionaries} @{snd fixtureDictionaries} state = True)
