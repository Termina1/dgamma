module DGamma.L2R70OriginalSupportSound

import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality.Core
import Decidable.Decidable
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportSolution
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R27Program
import DGamma.L2R29Occupancy
import DGamma.L2R34Protocol
import DGamma.L2R36SupportAtCell
import DGamma.L2R53Publisher
import DGamma.L2R64FalseObserver
import DGamma.L2R65YieldingOwner
import DGamma.L2R70LiveEndpointRow
import DGamma.L2R70OriginalEndpointRows
import DGamma.L2R70SupportedProvider

%default total
%unbound_implicits off

||| Prove that each nominated name is in computed support: Child3 uses
||| supported parent0, and Root6 uses a real supported False provider.
export
0 originalSupportSound : {state : SystemState Nat Bool (\_ => Unit) Unit String} -> (rows : OriginalEndpointRows state) ->
  (n : Nat) -> (0 member : Elem n [0,3,5,6,8]) -> isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n state = True
originalSupportSound {state} rows n member = select [0,3,5,6,8]
  (zero :: three :: five :: six :: eight :: []) member
  where
    supported : Nat -> Bool
    supported actor = isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} actor state

    0 select : (keys : List Nat) -> (0 proofs : All (\actor => supported actor = True) keys) ->
      (0 at : Elem n keys) -> supported n = True
    select [] [] at = absurd at
    select (_ :: _) (here :: _) Here = here
    select (_ :: rest) (_ :: later) (There at) = select rest later at

    0 rootNoNeeds : {actor : Nat} -> {comp : Component Bool (\_ => Unit) Unit String} ->
      (row : LiveEndpointRow state actor Root comp) -> (0 empty : dependencies (componentDependencies comp) = []) ->
      supported actor = True
    rootNoNeeds {actor} row empty = computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) actor state
      (actualRow row) Root (actualFound row) (actualParent row) (actualLive row)
      (trans (cong (\c => dependencies (componentDependencies c)) (actualComponent row)) empty)

    0 zero : supported 0 = True
    zero = rootNoNeeds (rowZero rows) Refl

    0 three : supported 3 = True
    three = trans (computedSupportAtCell (fst fixtureDictionaries) (snd fixtureDictionaries) 3 state
      (actualRow (rowThree rows)) (ChildOf 0) (actualFound (rowThree rows)) (actualParent (rowThree rows)) (actualLive (rowThree rows))
      (cong (\c => dependencies (componentDependencies c)) (actualComponent (rowThree rows)))) zero

    0 five : supported 5 = True
    five = rootNoNeeds (rowFive rows) Refl

    0 eight : supported 8 = True
    eight = rootNoNeeds (rowEight rows) Refl

    0 supplied : providerFromPredicate @{fst fixtureDictionaries} @{snd fixtureDictionaries} {name = Nat} {key = Bool} {value = \_ => Unit} {world = Unit} {error = String}
      False supported (registryFibers {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} (registry state)) = True
    supplied = supportedProvider (fst fixtureDictionaries) (snd fixtureDictionaries) supported False (registryFibers {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \_ => Unit} (registry state))
      5 (actualRow (rowFive rows)) (lookupFiberInRegistryEntries (fst fixtureDictionaries) (registry state) 5
        (actualRow (rowFive rows)) (actualFound (rowFive rows))) five
      (cong (\c => listMember @{snd fixtureDictionaries} False (dependencies (componentProvisions c))) (actualComponent (rowFive rows)))

    0 six : supported 6 = True
    six = trans (supportSetIsSolution (fst fixtureDictionaries) (snd fixtureDictionaries) state 6)
      (rewrite actualFound (rowSix rows) in rewrite actualParent (rowSix rows) in rewrite actualLive (rowSix rows) in
        rewrite actualComponent (rowSix rows) in rewrite supplied in Refl)
