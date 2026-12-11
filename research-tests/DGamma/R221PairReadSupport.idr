module DGamma.R221PairReadSupport

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.Section3Example
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R220BATrajectory
import DGamma.R221PhysicalOccurrence
import DGamma.R213TwoProvisionBlocks
import DGamma.R221BABlockFirst
import DGamma.R221BABlockSecond
import DGamma.CP5RawClosingRankSpike
import DGamma.Core
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213ProvisionSource
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Actual source-body reads: the attached forced roots of the two AB blocks,
||| not global slots relabeled as body witnesses. Offset four follows the
||| four physical core edges and does not include the separate opening.
export
0 r221ABForcedBodyBirths :
  ((six : LocatedActionOccurrence (OInsert 6 Root providerComponent) (blockBody r213PairLeftBlock) **
      locatedActionOrdinal six = 4),
   (two : LocatedActionOccurrence (OInsert 2 Root providerComponent) (blockBody r213PairRightBlock) **
      locatedActionOrdinal two = 4))
r221ABForcedBodyBirths =
  (r221LocateRead (blockBody r213PairLeftBlock) 4 (OInsert 6 Root providerComponent) Refl,
   r221LocateRead (blockBody r213PairRightBlock) 4 (OInsert 2 Root providerComponent) Refl)

||| The initial registry cannot have a moved entry. Every non-fixed raw
||| name has an actual O-Insert in one of the selected original bodies.
export
0 r221BoundaryNameSupport :
  (((selected : Nat) -> (fiber : Fiber Nat ToyKey ToyValue ToyRuntime String) ->
      lookupFiber @{the (DecEq Nat) %search} selected (registry (r213PairCut 0)) = Just fiber ->
      renameForward r220NameSwap selected = selected),
   (selected : Nat) -> Not (renameForward r220NameSwap selected = selected) ->
      (parent : Parent Nat ** component : Component ToyKey ToyValue ToyRuntime String **
        Either (LocatedActionOccurrence (OInsert selected parent component) (blockBody r213PairLeftBlock))
               (LocatedActionOccurrence (OInsert selected parent component) (blockBody r213PairRightBlock))))
r221BoundaryNameSupport = (initialFixed, movedBody)
  where
    0 initialFixed : (selected : Nat) -> (fiber : Fiber Nat ToyKey ToyValue ToyRuntime String) ->
      lookupFiber @{the (DecEq Nat) %search} selected (registry (r213PairCut 0)) = Just fiber ->
      renameForward r220NameSwap selected = selected
    initialFixed selected fiber found = case found of Refl impossible

    0 movedBody : (selected : Nat) -> Not (renameForward r220NameSwap selected = selected) ->
      (parent : Parent Nat ** component : Component ToyKey ToyValue ToyRuntime String **
        Either (LocatedActionOccurrence (OInsert selected parent component) (blockBody r213PairLeftBlock))
               (LocatedActionOccurrence (OInsert selected parent component) (blockBody r213PairRightBlock)))
    movedBody 0 changed = void (changed Refl)
    movedBody 1 changed = void (changed Refl)
    movedBody 2 changed = (Root ** providerComponent ** Right (fst (snd r221ABForcedBodyBirths)))
    movedBody 3 changed = void (changed Refl)
    movedBody 4 changed = void (changed Refl)
    movedBody 5 changed = void (changed Refl)
    movedBody 6 changed = (Root ** providerComponent ** Left (fst (fst r221ABForcedBodyBirths)))
    movedBody (S (S (S (S (S (S (S remaining))))))) changed = void (changed Refl)
