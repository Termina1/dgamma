module DGamma.L2R92PacketProvisionPermissions

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData

%default total
%unbound_implicits off

||| Provision permission at every boundary of the very same old packet.
||| The initial and final states are both checked by the production scan.
public export
record PacketProvisionPermissions (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String)
  (comp : Component Bool (\_ => Unit) Unit String) where
  constructor MkPacketProvisionPermissions
  0 allowedBeforeChild : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 0) = True
  0 allowedAfterChild : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 1) = True
  0 allowedAfterBegin : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 2) = True
  0 allowedAfterFinish : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 3) = True
  0 allowedAfterRetire : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 4) = True
  0 allowedAfterRemove : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 5) = True
