module DGamma.L2R65ChildRelease

import Data.List
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.L2R10OrdinalData
import DGamma.L2R30LeafFrames
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R65ChildBirth
import DGamma.L2R65OwnerFinished

%default total
%unbound_implicits off

||| The exact native controls after Finish, with a ReadyLeaf and singleton
||| release route at the physical Remove source for the attachment consumer.
public export
record ChildRelease {opened : SystemState Nat Bool (\_ => Unit) Unit String}
  {birth : ChildBirth opened} (finish : OwnerFinished birth) where
  constructor MkChildRelease
  releaseWorld : Unit
  releaseCells : Registry Nat Bool (\_ => Unit) Unit String
  0 childRetired : checkedApplyAction @{fst fixtureDictionaries} @{snd fixtureDictionaries}
    (ORetire 7) (finishEnd finish) = Just (ORetireTag, MkSystemState releaseWorld releaseCells)
  childReady : ReadyLeaf Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) 6 7 releaseCells
  childRoute : ReleaseRoute {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    (fst fixtureDictionaries) (snd fixtureDictionaries) releaseWorld releaseCells
    [7] [] (MkSystemState releaseWorld (deleteBinding @{fst fixtureDictionaries} 7 releaseCells))
  0 activeOwnerRetained : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 6 (deleteBinding @{fst fixtureDictionaries} 7 releaseCells) = Just (activeOwnerRow finish)
  0 publishedProviderRetained : lookupFiber {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
    @{fst fixtureDictionaries} 5 (deleteBinding @{fst fixtureDictionaries} 7 releaseCells) = lookupFiber @{fst fixtureDictionaries} 5 (registry opened)
