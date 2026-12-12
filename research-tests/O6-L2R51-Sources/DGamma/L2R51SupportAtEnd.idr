module DGamma.L2R51SupportAtEnd

import Builtin
import Prelude.Basics
import Prelude.Types
import Prelude.Num
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorStates
import DGamma.L2R34Protocol
import DGamma.L2R34Native
import DGamma.L2R38Root45Cells
import DGamma.L2R38SupportRoster
import DGamma.L2R39RosterActivity
import DGamma.L2R36SupportAtCell

%default total
%unbound_implicits off

||| Support and activity agree pointwise on the actual endpoint. This
||| finite roster proof does not invoke Lemma 70's totality hypothesis.
export
0 root45SupportMatchesActive : (end : SystemState Nat Bool (\key => Unit) Unit String) ->
  (0 cells : Root45Cells end) -> SupportMatchesActive (fst fixtureDictionaries) (snd fixtureDictionaries) end
root45SupportMatchesActive end cells n = case isElem @{fst fixtureDictionaries} n [0,3,4,5] of
  Yes member => trans (supportAtRoot45Member end cells n member) (sym (fst (root45RosterActivity end cells n member)))
  No outside => bothAbsent (actualAbsent n outside)
  where
    0 modelAbsent : (selected : Nat) -> (0 outside : Not (Elem selected [0,3,4,5])) ->
      lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
        @{fst fixtureDictionaries} selected (registry (siblingState 14)) = Nothing
    modelAbsent 0 outside = void (outside Here)
    modelAbsent 1 outside = Refl
    modelAbsent 2 outside = Refl
    modelAbsent 3 outside = void (outside (There Here))
    modelAbsent 4 outside = void (outside (There (There Here)))
    modelAbsent 5 outside = void (outside (There (There (There Here))))
    modelAbsent (S (S (S (S (S (S later)))))) outside = Refl
    0 actualAbsent : (selected : Nat) -> (0 outside : Not (Elem selected [0,3,4,5])) ->
      lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
        @{fst fixtureDictionaries} selected (registry end) = Nothing
    actualAbsent selected outside = trans
      (otherAfter45 cells selected (\same => outside (replace {p = \k => Elem k [0,3,4,5]} (sym same) (There Here)))
        (\same => outside (replace {p = \k => Elem k [0,3,4,5]} (sym same) (There (There Here))))
        (\same => outside (replace {p = \k => Elem k [0,3,4,5]} (sym same) (There (There (There Here))))))
      (modelAbsent selected outside)
    0 bothAbsent : (0 absent : lookupFiber {name = Nat} {key = Bool} {world = Unit} {error = String} {value = \key => Unit}
      @{fst fixtureDictionaries} n (registry end) = Nothing) ->
      isSupported @{fst fixtureDictionaries} @{snd fixtureDictionaries} n end = supportedActiveAt @{fst fixtureDictionaries} n end
    bothAbsent absent = trans (computedSupportAtAbsent (fst fixtureDictionaries) (snd fixtureDictionaries) n end absent)
      (sym (rewrite absent in Refl))
