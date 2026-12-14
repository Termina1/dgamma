module DGamma.R248ReturnedHistoryCut

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.CP5O19ExpandedControlReplaySpike
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R240SealedHead
import DGamma.R247ControlPhase
import DGamma.CP4DeletionGenerationScan
import DGamma.R221BABlockShape
import DGamma.R221PhysicalOccurrence
import DGamma.CP5RawClosingRankSpike
import DGamma.R248NativeCutScan
import DGamma.R248LiveAt
import DGamma.CP5O20HistoryNameTransportSpike
import DGamma.CP5O20AllNameSynchronizationSpike
import DGamma.R248ReturnedAllNameCut
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Both final native scans have only their original Root4@0 and Root0@1
||| live. Combine their authentic scanner environments with the checked
||| R220 all-name cut and the same operational generation/name bijections.
||| This cut is about live history; it does not couple literal external
||| historical root births that have already been physically removed.
public export
0 r248ReturnedHistoryCut :
  O20HistoryCut Nat ToyKey ToyRuntime String ToyValue (the (DecEq Nat) %search) r220GenerationSwap
    (r248LiveAt (the (DecEq Nat) %search) 18 (licensedTrace r213PairPlan))
    (r248LiveAt (the (DecEq Nat) %search) 18 (licensedTrace (snd r220BAPlan)))
    (r213PairCut 18) (fst r220BAPlan)
r248ReturnedHistoryCut = MkO20HistoryCut r220NameSwap r248ReturnedAllNameCut
  (\selected, stamp, found => readLive (renameForward r220NameSwap) (generationForward r220GenerationSwap)
    (sym (cong generationName (fst rootZero))) (sym (cong generationName (fst rootFour))) selected stamp found)
  (\selected, stamp, found => readLive (renameBackward r220NameSwap) (generationBackward r220GenerationSwap)
    (sym (cong generationName (snd rootZero))) (sym (cong generationName (snd rootFour))) selected stamp found)
  where
    0 certify : (actor, ordinal : Nat) -> renameForward r220NameSwap actor = actor ->
      renameForward r220PositionSwap ordinal = ordinal ->
      (source : LocatedActionOccurrence (OInsert actor Root r174ProvisionParent) (licensedTrace r213PairPlan) **
        locatedActionOrdinal source = ordinal) ->
      (target : LocatedActionOccurrence (OInsert (renameForward r220NameSwap actor) Root r174ProvisionParent)
        (licensedTrace (snd r220BAPlan)) ** locatedActionOrdinal target = ordinal) ->
      (generationForward r220GenerationSwap (MkRegistrationGeneration actor ordinal) = MkRegistrationGeneration actor ordinal,
       generationBackward r220GenerationSwap (MkRegistrationGeneration actor ordinal) = MkRegistrationGeneration actor ordinal)
    certify actor ordinal same fixed (source ** leftAt) (target ** rightAt) =
      case r220BirthStamp source target (trans rightAt (sym (trans (cong (renameForward r220PositionSwap) leftAt) fixed))) of
        (forward, backward) =>
          (trans (cong (generationForward r220GenerationSwap) (sym (cong (MkRegistrationGeneration actor) leftAt)))
            (trans forward (cong2 MkRegistrationGeneration same rightAt)),
           trans (cong (generationBackward r220GenerationSwap) (sym (cong2 MkRegistrationGeneration same rightAt)))
            (trans backward (cong (MkRegistrationGeneration actor) leftAt)))

    0 rootZero : (generationForward r220GenerationSwap (MkRegistrationGeneration 0 1) = MkRegistrationGeneration 0 1,
      generationBackward r220GenerationSwap (MkRegistrationGeneration 0 1) = MkRegistrationGeneration 0 1)
    rootZero = certify 0 1 Refl Refl
      (r221LocateRead (licensedTrace r213PairPlan) 1 (OInsert 0 Root r174ProvisionParent) Refl)
      (r221LocateRead (licensedTrace (snd r220BAPlan)) 1 (OInsert 0 Root r174ProvisionParent) Refl)

    0 rootFour : (generationForward r220GenerationSwap (MkRegistrationGeneration 4 0) = MkRegistrationGeneration 4 0,
      generationBackward r220GenerationSwap (MkRegistrationGeneration 4 0) = MkRegistrationGeneration 4 0)
    rootFour = certify 4 0 Refl Refl
      (r221LocateRead (licensedTrace r213PairPlan) 0 (OInsert 4 Root r174ProvisionParent) Refl)
      (r221LocateRead (licensedTrace (snd r220BAPlan)) 0 (OInsert 4 Root r174ProvisionParent) Refl)

    0 readLive : (rename : Nat -> Nat) -> (move : RegistrationGeneration Nat -> RegistrationGeneration Nat) ->
      rename 0 = generationName (move (MkRegistrationGeneration 0 1)) ->
      rename 4 = generationName (move (MkRegistrationGeneration 4 0)) ->
      (selected : Nat) -> (stamp : RegistrationGeneration Nat) ->
      lookupCurrentGeneration @{the (DecEq Nat) %search} selected
        [(4, MkRegistrationGeneration 4 0), (0, MkRegistrationGeneration 0 1)] = Just stamp ->
      rename selected = generationName (move stamp)
    readLive rename move zero four Z stamp found = case justInjective found of Refl => zero
    readLive rename move zero four 1 stamp found = case found of Refl impossible
    readLive rename move zero four 2 stamp found = case found of Refl impossible
    readLive rename move zero four 3 stamp found = case found of Refl impossible
    readLive rename move zero four 4 stamp found = case justInjective found of Refl => four
    readLive rename move zero four (S (S (S (S (S more))))) stamp found = case found of Refl impossible
