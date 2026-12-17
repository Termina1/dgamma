module DGamma.L2R63ObserverSelectedCut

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
import DGamma.L2R63CompatibleCutComplete
import DGamma.L2R63KeylessRootFree

%default total
%unbound_implicits off

||| Root5's old physical cut is 3. The independently defined scanner
||| selects 1 on that very pre-birth history. Slot 0 crosses Root2 and
||| fails; slots after that can cross the two real lifecycle steps.
export
0 observerSelectedCut : (ran : ObserverEffectRun) ->
  (locatedActionOrdinal (fst (observerRootSites ran)) = 3,
   firstCompatibleCut (fst fixtureDictionaries) (snd fixtureDictionaries) (programLeaf Nothing)
     (nativePrefixAvailability (beforeActionOccurrence (fst (observerRootSites ran)))) = Just 1)
observerSelectedCut ran = (Refl, compatibleCutComplete ne ke (programLeaf Nothing) trail 1 good prior)
  where
    ne : DecEq Nat
    ne = fst fixtureDictionaries
    ke : DecEq Bool
    ke = snd fixtureDictionaries

    0 trail : AvailabilityTrace Nat Bool Bool String ProgramValue (beforeActionOccurrence (fst (observerRootSites ran)))
    trail = nativePrefixAvailability (beforeActionOccurrence (fst (observerRootSites ran)))

    0 good : rootCutCompatible Nat Bool Bool String ProgramValue ne ke (programLeaf Nothing) 1 trail = True
    good = trans holdsToEnd (keylessRootFree ke (programLeaf Nothing) Refl (actionBeforeState (fst (observerRootSites ran))))
      where
        0 holdsToEnd : rootCutCompatible Nat Bool Bool String ProgramValue ne ke (programLeaf Nothing) 1 trail =
          rootDeclaredProvisionsFree Nat Bool Bool String ProgramValue ke (programLeaf Nothing) (actionBeforeState (fst (observerRootSites ran)))
        holdsToEnd = Refl

    0 prior : (i : Nat) -> (0 strict : LT i 1) -> rootCutCompatible Nat Bool Bool String ProgramValue ne ke (programLeaf Nothing) i trail = False
    prior Z strict = Refl
    prior (S i) (LTESucc beyond) = absurd beyond
