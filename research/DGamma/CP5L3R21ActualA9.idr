module DGamma.CP5L3R21ActualA9

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R13AssemblePhysicalA9
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13ControlRowTransport
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21NoControlWord
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Genuine A9 at the actual historical map. This pair has no generated
||| retire/remove occurrences: both physical A9 domains are proved empty
||| from the original tapes, not assumed or compared after canonicalization.
public export
0 l3r21ActualA9 : GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) (the (DecEq Nat) %search)
  (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))
  (snd l3r21FixedMaps)
l3r21ActualA9 = l3r13AssemblePhysicalA9 (the (DecEq Nat) %search)
  (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))
  (snd l3r21FixedMaps) (\row, found => void (empty False row found)) (\row, found => void (empty True row found))
  where
    0 plan : (side : Bool) -> All (\action => (at : Nat) -> (env : GenerationEnvironment Nat) ->
      (source : SystemState Nat Void (const Unit) Unit Void) ->
      l3r13ControlHead (the (DecEq Nat) %search) at env source action = []) (l3r21RetainedWord side)
    plan False = [\_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl]
    plan True = [\_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl, \_, _, _ => Refl]

    0 none : (side : Bool) -> l3r13ControlRoster {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
      (the (DecEq Nat) %search) 0 [] (DPair.fst (DPair.snd (l3r21RetainedReach side))) = []
    none side = l3r21NoControlWord 0 [] (DPair.snd (DPair.snd (l3r21RetainedReach side))) (plan side)

    0 empty : (side : Bool) -> (row : (Nat, Bool, RegistrationGeneration Nat)) ->
      Elem row (l3r13ControlRoster {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
        (the (DecEq Nat) %search) 0 [] (DPair.fst (DPair.snd (l3r21RetainedReach side)))) -> Void
    empty side row found = uninhabited (replace {p = Elem row} (none side) found)
