module DGamma.L2R69PublicationRootlessCuts

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R32PhysicalCuts
import DGamma.L2R32RouteBirths
import DGamma.L2R53NativePublisher
import DGamma.L2R54PublicationTape
import DGamma.L2R66RootBirthNames
import DGamma.L2R69RootlessCuts
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| The actual publisher's Begin and Finish are not root births.
export
0 publicationRootlessCuts : {initial, start : SystemState Nat Bool (\_ => Unit) Unit String} ->
  (prior : Transitions initial start) -> (life : PublishedRootLife 5 False start) ->
  NativeCutFacts (RootBirthAtCut (fst fixtureDictionaries) (snd fixtureDictionaries)) prior (rootFivePublicationTape life)
publicationRootlessCuts prior life = rootlessCuts (fst fixtureDictionaries) (snd fixtureDictionaries)
  prior (rootFivePublicationTape life) Refl
