module DGamma.L2R56FourFrame

import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R53Publisher
import DGamma.L2R53NativePublisher
import DGamma.L2R54RootFourFrame

%default total
%unbound_implicits off

||| The fresh Root4 cell is preserved by both checked Root5 lifecycle edges.
||| Derive each foreign update from its own projected raw action.
export
0 rootFourAcrossFive : {released : Registry Nat Bool (\_ => Unit) Unit String} ->
  {word : List Nat} -> {end : SystemState Nat Bool (\_ => Unit) Unit String} ->
  ReleaseRoute (fst fixtureDictionaries) (snd fixtureDictionaries) () released word
    [(4, publishingRoot True), (5, publishingRoot False)] end ->
  (life : PublishedRootLife 5 False end) ->
  (lookupFiber @{fst fixtureDictionaries} 4 (registry (pubOpened life)) =
     Just (freshFiber (publishingRoot True) Root),
   lookupFiber @{fst fixtureDictionaries} 4 (registry (pubEnd life)) =
     Just (freshFiber (publishingRoot True) Root))
rootFourAcrossFive {end} route life = (atBegin, trans endFrame atBegin)
  where
    0 distinct : Not (the Nat 4 = 5)
    distinct Refl impossible

    0 atBegin : lookupFiber @{fst fixtureDictionaries} 4 (registry (pubOpened life)) =
      Just (freshFiber (publishingRoot True) Root)
    atBegin = trans
      (systemLocalUpdateForeign (fst fixtureDictionaries) 4 5 distinct end (pubOpened life)
        (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries)
          (LBegin 5) end (pubOpened life) LBeginTag
          (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
            (LBegin 5) end (pubOpened life) LBeginTag (pubBegan life))))
      (rootFourAtOrderedEnd route)

    0 endFrame : lookupFiber {name = Nat} {key = Bool} {value = (\_ => Unit)} {world = Unit} {error = String}
        @{fst fixtureDictionaries} 4 (registry (pubEnd life)) =
      lookupFiber {name = Nat} {key = Bool} {value = (\_ => Unit)} {world = Unit} {error = String}
        @{fst fixtureDictionaries} 4 (registry (pubOpened life))
    endFrame = systemLocalUpdateForeign (fst fixtureDictionaries) 4 5 distinct
      (pubOpened life) (pubEnd life)
      (applyActionLocalUpdate (fst fixtureDictionaries) (snd fixtureDictionaries)
        (LAdvance 5) (pubOpened life) (pubEnd life) LFinishTag
        (checkedActionProjects (fst fixtureDictionaries) (snd fixtureDictionaries)
          (LAdvance 5) (pubOpened life) (pubEnd life) LFinishTag (pubFinished life)))
