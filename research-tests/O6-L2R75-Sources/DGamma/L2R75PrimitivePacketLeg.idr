module DGamma.L2R75PrimitivePacketLeg

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5AvailabilityAwarePlacement
import DGamma.L2R5Extensional
import DGamma.L2R10OrdinalData
import DGamma.L2R18NativePassage
import DGamma.L2R74NativeCatalogLex

%default total
%unbound_implicits off

||| A required leg of the restricted factorization. The R18 square is on
||| the exact neighboring tapes, at the exact pair cut, with the original
||| Root payload. A catalog descent or equal tagged word is not a square.
public export
record PrimitivePacketLeg
  {first, oldEnd, newEnd : SystemState Nat Bool (\_ => Unit) Unit String}
  {old : Transitions first oldEnd} {new : Transitions first newEnd}
  (oldTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) old)
  (newTrail : DGamma.CP5AvailabilityAwarePlacement.AvailabilityTrace Nat Bool Unit String (\_ => Unit) new)
  (root : Nat) (comp : Component Bool (\_ => Unit) Unit String)
  (crossed : Action Nat Bool (\_ => Unit) Unit String) (cut : Nat) where
  constructor MkPrimitivePacketLeg
  0 primitiveGeometry : NativeRootPassage Nat Bool Unit String (\_ => Unit) old new
  0 primitiveRoot : passageRoot primitiveGeometry = root
  0 primitiveComponent : passageComponent primitiveGeometry = comp
  0 primitiveCrossed : passageCrossed primitiveGeometry = crossed
  0 primitiveCut : transitionCount (passagePrefix primitiveGeometry) = cut
  0 primitiveOrder : SameExternalOrchestration (fst fixtureDictionaries) old new
  0 primitiveEndpoints : RegistryExtensional Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) oldEnd newEnd
  0 primitiveLex : NativeCatalogLex (fst fixtureDictionaries) (snd fixtureDictionaries) oldTrail newTrail root
