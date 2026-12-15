module DGamma.CP5L3R33RetirePacket

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R11CheckedWordLive
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R33LiteralWords
import DGamma.CP5L3R33RetireSourceParent
import DGamma.Metatheory
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33RetiredFork
import Data.List
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Authenticate the actual right-only generated retirement, with the
||| child's still-current generation scanned along the native prefix.
public export
0 l3r33RetirePacket :
  (event : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit)
    (the (DecEq Nat) %search) (rightTape l3r33ActualFork) **
    (generatedRemoval event = False, generatedActor event = 2, generatedParent event = 0,
      generatedCurrent event = MkRegistrationGeneration 2 5, locatedActionOrdinal (generatedOccurrence event) = 8))
l3r33RetirePacket = pack l3r33ActualFork l3r33RetireSourceParent (snd (snd l3r33LiteralWords))
  (stampFromWord (prefixActions l3r33ActualFork) (fst (snd l3r33LiteralWords)))
  where
    0 retireNeutral : (ops : List (Action Nat Void (const Unit) Unit Void)) ->
      (site : Nat) -> (live : GenerationEnvironment Nat) ->
      l3r11WordLiveEnvironment (the (DecEq Nat) %search) site live (ops ++ [ORetire 2]) =
        l3r11WordLiveEnvironment (the (DecEq Nat) %search) site live ops
    retireNeutral [] _ _ = Refl
    retireNeutral (op :: rest) site live = retireNeutral rest (S site)
      (advanceGenerationEnvironment @{the (DecEq Nat) %search} site op live)

    0 stampFromWord : (ops : List (Action Nat Void (const Unit) Unit Void)) ->
      ops ++ [ORetire 2] = [OInsert 0 Root (l3r7FixtureComponent 1), OInsert 4 Root (l3r7FixtureComponent 2),
        LBegin 4, LAdvance 4, LBegin 0, OInsert 2 (ChildOf 0) (l3r7FixtureComponent 3), LAdvance 0, LAdvance 0, ORetire 2] ->
      lookupCurrentGeneration @{the (DecEq Nat) %search} 2 (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] ops) =
        Just (MkRegistrationGeneration 2 5)
    stampFromWord ops full = trans (cong (lookupCurrentGeneration @{the (DecEq Nat) %search} 2) (sym (retireNeutral ops 0 [])))
      (cong (\word => lookupCurrentGeneration @{the (DecEq Nat) %search} 2
        (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] word)) full)

    0 pack : {leftEnd : SystemState Nat Void (const Unit) Unit Void} ->
      {left : Transitions (MkSystemState () emptyContext) leftEnd} ->
      (forked : L3R33RetiredFork left) ->
      (0 parent : map fiberParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 2 (registry (atFork forked))) = Just (ChildOf 0)) ->
      (0 position : transitionCount (forkPrefix forked) = 8) ->
      (0 current : lookupCurrentGeneration @{the (DecEq Nat) %search} 2
        (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (prefixActions forked)) = Just (MkRegistrationGeneration 2 5)) ->
      (event : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit)
        (the (DecEq Nat) %search) (rightTape forked) **
        (generatedRemoval event = False, generatedActor event = 2, generatedParent event = 0,
          generatedCurrent event = MkRegistrationGeneration 2 5, locatedActionOrdinal (generatedOccurrence event) = 8))
    pack (MkL3R33RetiredFork source word prior _ native _ _ after fires right split _) parent position current =
      readParent (lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
        @{the (DecEq Nat) %search} 2 (registry source)) Refl parent
      where
        0 readParent : (seen : Maybe (Fiber Nat Void (const Unit) Unit Void)) ->
          (0 found : lookupFiber {key = Void} {value = const Unit} {world = Unit} {error = Void}
            @{the (DecEq Nat) %search} 2 (registry source) = seen) ->
          (0 generated : map fiberParent seen = Just (ChildOf 0)) ->
          (event : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit)
            (the (DecEq Nat) %search) right **
            (generatedRemoval event = False, generatedActor event = 2, generatedParent event = 0,
              generatedCurrent event = MkRegistrationGeneration 2 5, locatedActionOrdinal (generatedOccurrence event) = 8))
        readParent Nothing _ Refl impossible
        readParent (Just cell) found generated = case l3r11CheckedWordLive 0 [] native of
          (site ** scanned) => (MkLocatedGeneratedOrchestration 2 False
            (MkLocatedActionOccurrence source after prior (Fired (the (DecEq Nat) %search)
              (the (DecEq Void) %search) (ORetire 2) ORetireTag fires) NoTransitions Refl (sym split))
            cell 0 found (justInjective generated) site (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] word)
            scanned (MkRegistrationGeneration 2 5) current ** (Refl, Refl, Refl, Refl, position))
