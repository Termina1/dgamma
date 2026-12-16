module DGamma.CP5L3R21CurrentRows

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedWord
import Data.List
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All current-generation rows at the independently scanned live
||| environments. This transport depends on the stipulated maps only.
public export
0 l3r21CurrentRows :
  ( ((name : Nat) -> (stamp : RegistrationGeneration Nat) ->
       lookupCurrentGeneration @{the (DecEq Nat) %search} name
         (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False)) = Just stamp ->
       (target : RegistrationGeneration Nat **
         (generationForward (snd l3r21FixedMaps) stamp = target,
          lookupCurrentGeneration @{the (DecEq Nat) %search} (renameForward (fst l3r21FixedMaps) name)
            (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True)) = Just target))),
    ((name : Nat) -> (stamp : RegistrationGeneration Nat) ->
       lookupCurrentGeneration @{the (DecEq Nat) %search} name
         (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord True)) = Just stamp ->
       (target : RegistrationGeneration Nat **
         (generationBackward (snd l3r21FixedMaps) stamp = target,
          lookupCurrentGeneration @{the (DecEq Nat) %search} (renameBackward (fst l3r21FixedMaps) name)
            (l3r11WordLiveEnvironment (the (DecEq Nat) %search) 0 [] (l3r21RetainedWord False)) = Just target))) )
l3r21CurrentRows = (toRight, toLeft)
  where
    leftRows : GenerationEnvironment Nat
    leftRows = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (1, MkRegistrationGeneration 1 3)]

    rightRows : GenerationEnvironment Nat
    rightRows = [(0, MkRegistrationGeneration 0 0), (4, MkRegistrationGeneration 4 1), (2, MkRegistrationGeneration 2 5)]

    0 toRight : (name : Nat) -> (stamp : RegistrationGeneration Nat) ->
      lookupCurrentGeneration @{the (DecEq Nat) %search} name leftRows = Just stamp ->
      (target : RegistrationGeneration Nat **
        (generationForward (snd l3r21FixedMaps) stamp = target,
         lookupCurrentGeneration @{the (DecEq Nat) %search} (renameForward (fst l3r21FixedMaps) name) rightRows = Just target))
    toRight 0 _ Refl = (_ ** (Refl, Refl))
    toRight 1 _ Refl = (_ ** (Refl, Refl))
    toRight 2 _ Refl impossible
    toRight 3 _ Refl impossible
    toRight 4 _ Refl = (_ ** (Refl, Refl))
    toRight (S (S (S (S (S rest))))) _ Refl impossible

    0 toLeft : (name : Nat) -> (stamp : RegistrationGeneration Nat) ->
      lookupCurrentGeneration @{the (DecEq Nat) %search} name rightRows = Just stamp ->
      (target : RegistrationGeneration Nat **
        (generationBackward (snd l3r21FixedMaps) stamp = target,
         lookupCurrentGeneration @{the (DecEq Nat) %search} (renameBackward (fst l3r21FixedMaps) name) leftRows = Just target))
    toLeft 0 _ Refl = (_ ** (Refl, Refl))
    toLeft 1 _ Refl impossible
    toLeft 2 _ Refl = (_ ** (Refl, Refl))
    toLeft 3 _ Refl impossible
    toLeft 4 _ Refl = (_ ** (Refl, Refl))
    toLeft (S (S (S (S (S rest))))) _ Refl impossible
