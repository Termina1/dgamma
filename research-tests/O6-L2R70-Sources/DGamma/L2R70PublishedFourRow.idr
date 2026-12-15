module DGamma.L2R70PublishedFourRow

import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R53NativePublisher
import DGamma.L2R53Publisher
import DGamma.L2R54RootFourFrame
import DGamma.L2R65PublicationForeignRow

%default total
%unbound_implicits off

||| Read Root4 at the Retire source on either real ordered route. This
||| lookup is not inferred from a name, an action word or the other branch.
export
0 publishedFourRow : {source : Registry Nat Bool (\_ => Unit) Unit String} -> {word : List Nat} ->
  {start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (route : ReleaseRoute {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    (fst fixtureDictionaries) (snd fixtureDictionaries) () source word
    [(4, publishingRoot True), (5, publishingRoot False)] start) ->
  (life : PublishedRootLife 5 False start) ->
  lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit}
    @{fst fixtureDictionaries} 4 (registry (pubEnd life)) = Just (freshFiber (publishingRoot True) Root)
publishedFourRow route life = trans (publicationForeignRow life 4 distinct) (rootFourAtOrderedEnd route)
  where
    0 distinct : Not (the Nat 4 = 5)
    distinct Refl impossible
