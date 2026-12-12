module DGamma.L2R51ScheduleReplay

import Builtin
import Prelude.Basics
import Prelude.Types
import Data.DPair
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike

%default total
%unbound_implicits off

||| Attach relational replay using the schedule's own dependent
||| state-and-tape readback. The selected schedule is the input record;
||| no separately named tape or independently chosen schedule is identified.
export
0 attachPreparedReplay : {name, key, world, error : Type} -> {value : key -> Type} ->
  {0 ne : DecEq name} -> {0 ke : DecEq key} -> {0 protocol : RegistrationProtocol key value world error} ->
  {0 initial, originalEnd, returnedEnd : SystemState name key value world error} ->
  {0 original : Transitions initial originalEnd} -> {0 returned : Transitions initial returnedEnd} ->
  {0 order : List name} ->
  (certificate : (schedule : CanonicalSchedule name key world error value protocol ne ke original **
    (the (cut : SystemState name key value world error ** Transitions initial cut)
      (canonicalFinal schedule ** canonicalTrace schedule) = (returnedEnd ** returned),
     supportOrder schedule = order,
     endpointWithdrawnNames (canonicalEndpoint schedule) = [],
     endpointWithdrawnGenerations (canonicalEndpoint schedule) = []))) ->
  (0 replay : RelationalReplayCorrespondence name key world error value original returned) ->
  (schedule : CanonicalSchedule name key world error value protocol ne ke original **
    (the (cut : SystemState name key value world error ** Transitions initial cut)
      (canonicalFinal schedule ** canonicalTrace schedule) = (returnedEnd ** returned),
     supportOrder schedule = order,
     endpointWithdrawnNames (canonicalEndpoint schedule) = [],
     endpointWithdrawnGenerations (canonicalEndpoint schedule) = [],
     RelationalReplayCorrespondence name key world error value original (canonicalTrace schedule)))
attachPreparedReplay {name} {key} {world} {error} {value} {initial} {original}
    (schedule ** (tape, roster, names, generations)) replay =
  (schedule ** (tape, roster, names, generations,
    replace {p = \pair => RelationalReplayCorrespondence name key world error value original (DPair.snd pair)}
      (sym tape) replay))
