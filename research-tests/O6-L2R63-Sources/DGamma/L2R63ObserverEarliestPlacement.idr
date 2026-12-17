module DGamma.L2R63ObserverEarliestPlacement

import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R24SingletonFinish
import DGamma.L2R63NoRegistrationObserver
import DGamma.L2R63SingletonOpened
import DGamma.L2R63ObserverCut
import DGamma.L2R63ObserverBirth
import DGamma.L2R63ObserverInsert
import DGamma.L2R63ObserverBeginShape
import DGamma.L2R63ObserverEffectRun
import DGamma.L2R63ObserverPhysicalFinish
import DGamma.L2R63ObserverLateShape
import DGamma.L2R63ObserverTapes
import DGamma.L2R63ObserverRootSites
import DGamma.L2R63NativePrefixAvailability
import DGamma.L2R63FirstCompatibleCut
import DGamma.L2R63CompatibleCutSound
import DGamma.L2R63ObserverSelectedCut

%default total
%unbound_implicits off

||| Authentic production A8 placement of Root5 on the actual reached
||| early tape. The old selector chooses this very ordinal. This is not
||| universal CanonicalInputPlacement or attachment to a forced release.
export
0 observerEarliestPlacement : (ran : ObserverEffectRun) ->
  (EarliestAvailableRootBirth Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries)
     (snd (observerTapes ran)) 5 (programLeaf Nothing) (snd (observerRootSites ran)),
   lookupFiber {key = Bool} {world = Bool} {error = String} {value = ProgramValue} @{fst fixtureDictionaries} 5
     (registry (actionBeforeState (snd (observerRootSites ran)))) = Nothing,
   firstCompatibleCut (fst fixtureDictionaries) (snd fixtureDictionaries) (programLeaf Nothing)
     (nativePrefixAvailability (beforeActionOccurrence (fst (observerRootSites ran)))) =
       Just (locatedActionOrdinal (snd (observerRootSites ran))))
observerEarliestPlacement ran = case compatibleCutSound ne ke (programLeaf Nothing) trail 1 Refl of
  (available, noneEarlier) => (MkEarliestAvailableRootBirth {nameEq = ne} {keyEq = ke}
    {root = 5} {component = programLeaf Nothing} {trace = snd (observerTapes ran)} {birth = snd (observerRootSites ran)}
    trail available (\earlier, strict => noneEarlier earlier strict), Refl, snd (observerSelectedCut ran))
  where
    ne : DecEq Nat
    ne = fst fixtureDictionaries
    ke : DecEq Bool
    ke = snd fixtureDictionaries

    0 trail : AvailabilityTrace Nat Bool Bool String ProgramValue (beforeActionOccurrence (snd (observerRootSites ran)))
    trail = nativePrefixAvailability (beforeActionOccurrence (snd (observerRootSites ran)))
