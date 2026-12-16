module DGamma.L2R92PacketProductionScreen

import Data.List
import Data.Maybe
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R11OpaqueCore
import DGamma.L2R32ProductionCut
import DGamma.L2R92PacketNonRootSources
import DGamma.L2R92PacketProvisionPermissions

%default total
%unbound_implicits off

||| Evaluate the production scanner on the exact assembled original trace.
||| Assembly/scan expose five conjunctions and the endpoint guard; no
||| checked operation, including the original Remove, is evaluated again.
export
0 packetProductionScreen : (states : Nat -> SystemState Nat Bool (\_ => Unit) Unit String) ->
  (old : CoreNativePacket states) -> (comp : Component Bool (\_ => Unit) Unit String) ->
  (0 allowed : PacketProvisionPermissions states comp) -> (0 internal : PacketNonRootSources states) ->
  DGamma.CP3.rootCutCompatible Nat Bool Unit String (\_ => Unit) (fst fixtureDictionaries) (snd fixtureDictionaries) comp 0
    (productionTape (assembledTrace (assembleCoreNative states old))) = True
packetProductionScreen states old comp allowed internal =
  crossing (allowedBeforeChild allowed) (insertNotRoot internal)
    (crossing (allowedAfterChild allowed) (beginNotRoot internal)
      (crossing (allowedAfterBegin allowed) (advanceNotRoot internal)
        (crossing (allowedAfterFinish allowed) (retireNotRoot internal)
          (crossing (allowedAfterRetire allowed) (removeNotRoot internal) (allowedAfterRemove allowed)))))
  where
    0 crossing : {available, isRoot, later : Bool} ->
      (0 yes : available = True) -> (0 no : isRoot = False) -> (0 rest : later = True) ->
      (available && not isRoot && later) = True
    crossing Refl Refl Refl = Refl
