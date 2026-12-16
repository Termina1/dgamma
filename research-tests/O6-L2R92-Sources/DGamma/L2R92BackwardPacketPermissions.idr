module DGamma.L2R92BackwardPacketPermissions

import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R92BeforeOriginalBeginPermission
import DGamma.L2R92BeforeOriginalFinishPermission
import DGamma.L2R92ChildInsertProvisionFrame
import DGamma.L2R92PacketProvisionPermissions
import DGamma.L2R92RemoveProvisionFrame
import DGamma.L2R92RetireProvisionFrame

%default total
%unbound_implicits off

||| Follow the original five checked operations backwards, retaining
||| permission at each source and at the final state.
export
0 backwardPacketPermissions : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (old : CoreNativePacket states) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (0 late : rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states 5) = True) ->
  PacketProvisionPermissions states comp
backwardPacketPermissions states old comp late = MkPacketProvisionPermissions at0 at1 at2 at3 at4 late
  where
    0 permitted : Nat -> Type
    permitted n = rootDeclaredProvisionsFree Nat Bool Unit String (\_ => Unit) (snd fixtureDictionaries) comp (states n) = True

    0 at4 : permitted 4
    at4 = trans (sym (removeProvisionFrame states old comp)) late

    0 at3 : permitted 3
    at3 = trans (sym (retireProvisionFrame states old comp)) at4

    0 at2 : permitted 2
    at2 = beforeOriginalFinishPermission states old comp at3

    0 at1 : permitted 1
    at1 = beforeOriginalBeginPermission states old comp at2

    0 at0 : permitted 0
    at0 = trans (sym (childInsertProvisionFrame states old comp)) at1
