module DGamma.CP5L3R22R21DemandStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R11WordLiveEnvironment
import DGamma.CP5L3R21DemandReadback
import DGamma.CP5L3R21DemandStamps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22R21EventDescriptor
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The endpoint demand scan is independent of historical matching. Every
||| demanded stamp on this real pair is the full stamp of its scanner event.
public export
0 l3r22R21DemandStamp : (side : Bool) -> (stamp : RegistrationGeneration Nat) ->
  Elem stamp (l3r21DemandStamps {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    (the (DecEq Nat) %search) (l3r11WordLiveEnvironment (the (DecEq Nat) %search) Z [] (l3r21RetainedWord side))
    (registry (DPair.fst (l3r21RetainedReach side)))) ->
  stamp = eventChildGeneration (l3r22R21EventDescriptor side)
l3r22R21DemandStamp side stamp demanded = only (replace {p = Elem stamp} (l3r21DemandReadback side) demanded) `trans` readback side
  where
    0 only : {item, head : RegistrationGeneration Nat} -> Elem item [head] -> item = head
    only Here = Refl
    only (There empty) = absurd empty
    0 readback : (order : Bool) ->
      MkRegistrationGeneration (if order then 2 else 1) (if order then 5 else 3) = eventChildGeneration (l3r22R21EventDescriptor order)
    readback False = Refl
    readback True = Refl
