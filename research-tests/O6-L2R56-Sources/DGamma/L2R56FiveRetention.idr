module DGamma.L2R56FiveRetention

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher

%default total
%unbound_implicits off

||| Root5's active publisher cell survives the two checked Root4 edges.
||| Its False binding is therefore still in that same cell at Root4 Finish.
export
0 rootFiveSurvivesFour : {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (firstLife : PublishedRootLife 5 False start) ->
  (secondLife : PublishedRootLife 4 True (pubEnd firstLife)) ->
  (lookupFiber @{fst fixtureDictionaries} 5 (registry (pubOpened secondLife)) = Just (pubCell firstLife),
   lookupFiber @{fst fixtureDictionaries} 5 (registry (pubEnd secondLife)) = Just (pubCell firstLife))
rootFiveSurvivesFour firstLife secondLife = (atBegin, trans endFrame atBegin)
  where
    0 distinct : Not (the Nat 5 = 4)
    distinct Refl impossible

    0 atBegin : lookupFiber @{fst fixtureDictionaries} 5 (registry (pubOpened secondLife)) =
      Just (pubCell firstLife)
    atBegin = trans
      (systemLocalUpdateForeign (fst fixtureDictionaries) 5 4 distinct (pubEnd firstLife) (pubOpened secondLife)
        (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries)
          (LBegin 4) (pubEnd firstLife) (pubOpened secondLife) LBeginTag
          (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
            (LBegin 4) (pubEnd firstLife) (pubOpened secondLife) LBeginTag (pubBegan secondLife))))
      (pubFound firstLife)

    0 endFrame : lookupFiber {name = Nat} {key = Bool} {value = (\_ => Unit)} {world = Unit} {error = String}
        @{fst fixtureDictionaries} 5 (registry (pubEnd secondLife)) =
      lookupFiber {name = Nat} {key = Bool} {value = (\_ => Unit)} {world = Unit} {error = String}
        @{fst fixtureDictionaries} 5 (registry (pubOpened secondLife))
    endFrame = systemLocalUpdateForeign (fst fixtureDictionaries) 5 4 distinct
      (pubOpened secondLife) (pubEnd secondLife)
      (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries)
        (LAdvance 4) (pubOpened secondLife) (pubEnd secondLife) LFinishTag
        (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
          (LAdvance 4) (pubOpened secondLife) (pubEnd secondLife) LFinishTag (pubFinished secondLife)))
