module DGamma.L2R63ObserverNotAttached

import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import DGamma.Coeffects
import DGamma.Calculus
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP4RuntimeBindings
import DGamma.L2R10OrdinalData
import DGamma.L2R14ActionShapes
import DGamma.L2R20DependentFixture
import DGamma.L2R21DependentProgram
import DGamma.L2R23ChainWord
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
import DGamma.L2R63NoSeedNoAttachment

%default total
%unbound_implicits off

||| Neither actual tape can contain any production attached bundle
||| occurrence. The only root births are keyless; although Root5 has
||| the real A8 placement, it is not an attached forced input.
export
0 observerNotAttached : (ran : ObserverEffectRun) ->
  (label : Action Nat Bool ProgramValue Bool String) -> (slot : Nat) ->
  (Not (AttachedBundleOccurrence Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries)
    (fst (observerTapes ran)) label slot),
   Not (AttachedBundleOccurrence Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries)
    (snd (observerTapes ran)) label slot))
observerNotAttached ran label slot = (deny (fst (observerTapes ran)) [Refl, (), (), Refl], deny (snd (observerTapes ran)) [Refl, Refl, (), ()])
  where
    birthKeyless : Action Nat Bool ProgramValue Bool String -> Type
    birthKeyless (OInsert _ Root component) = dependencies (componentProvisions component) = []
    birthKeyless _ = Unit

    0 deny : {0 last : SystemState Nat Bool ProgramValue Bool String} -> (run : Transitions (programState False 0) last) ->
      (0 keys : All birthKeyless (chainWord run)) ->
      Not (AttachedBundleOccurrence Nat Bool Bool String ProgramValue (fst fixtureDictionaries) (snd fixtureDictionaries) run label slot)
    deny run keys = noSeedNoAttachment (\root, component, wanted, found, declared =>
      absurd (replace {p = Elem wanted} (indexAll found keys) declared))
