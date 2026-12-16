module DGamma.CP5L3R53RankedOwnTable

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R43PortableStaticDemand
import DGamma.CP5L3R48OriginalUndoPair
import DGamma.CP5L3R52MappedProviderReads
import DGamma.CP5L3R52ViewProviderAt
import DGamma.CP5L3R53DemandInstallation
import DGamma.CP5L3R53LowerLocalInputs
import DGamma.CP5L3R53OwnTableFromEntries
import DGamma.CP5L3R53OwnTableLocalInputs
import DGamma.Metatheory
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Structural descent on a protocol rank bound. Read, then recurse on,
||| the actual installed provider at every demanded position. The local
||| observation law is used only after those individual entry proofs.
public export
0 l3r53RankedOwnTable :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} ->
  {first, endL, endR : SystemState name key value world error} ->
  {tapeL : Transitions first endL} -> {tapeR : Transitions first endR} ->
  {inputs : SameOrchestrationModuloGenerated nameEq keyEq tapeL tapeR} -> {actor : name} ->
  {component : Component key value world error} -> {parentL : Parent name} -> {bitL : Bool} ->
  {tableL : OwnedTable key value (componentProvisions component)} ->
  {undoL : LocalState key value world (componentProvisions component) -> LocalState key value world (componentProvisions component)} ->
  {viewL : View name (dependencies (componentDependencies component))} ->
  (pair : L3R48OriginalUndoPair inputs actor component parentL bitL tableL undoL viewL) ->
  L3R43PortableStaticDemand inputs -> (protocol : RegistrationProtocol key value world error) ->
  AlignedTransitions name key world error value nameEq keyEq tapeL ->
  AlignedTransitions name key world error value nameEq keyEq tapeR ->
  RegistrationDiscipline protocol nameEq tapeL -> RegistrationDiscipline protocol nameEq tapeR ->
  registryWellFormed @{nameEq} @{keyEq} first = True -> bindings (registry first) = [] ->
  quiet @{nameEq} @{keyEq} endL = True -> quiet @{nameEq} @{keyEq} endR = True ->
  noFailedFibers endL = True -> noFailedFibers endR = True ->
  TraceComponentsTotal nameEq keyEq tapeL -> TraceComponentsTotal nameEq keyEq tapeR ->
  (bound : Nat) -> L3R53LowerLocalInputs inputs protocol bound ->
  {rank : Nat} -> registrationRank protocol component = Just rank -> LT rank bound ->
  ownedValues tableL = ownedValues (peerUndoTable pair)
l3r53RankedOwnTable pair demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR
    totalL totalR Z observe declared less = case less of _ impossible
l3r53RankedOwnTable {keyEq} {component} {rank}
    pair demand protocol alignedL alignedR disciplineL disciplineR valid empty quietL quietR noFailureL noFailureR
    totalL totalR (S bound) observe declared (LTESucc below) =
  case observe pair declared (LTESucc below) of
    (seedSame, stepLaw) => l3r53OwnTableFromEntries pair alignedL alignedR valid seedSame stepLaw
      (\wanted, position =>
        case l3r53DemandInstallation pair demand protocol alignedL alignedR disciplineL disciplineR valid empty
          quietL quietR noFailureL noFailureR totalL totalR wanted position of
          (reads ** _ ** _ ** _ ** _ ** _ ** _ ** providerBodies ** lower ** _ ** (providerRank, ownRank, strictly, gotL, gotR)) =>
            (leftProviderValue reads **
              ( stableValuePresent (leftProviderSnapshot reads),
                trans (stableValuePresent (rightProviderSnapshot reads))
                  (sym (trans (sym gotL) (trans
                    (cong (lookupBinding @{keyEq} wanted)
                      (l3r53RankedOwnTable providerBodies demand protocol alignedL alignedR disciplineL disciplineR valid empty
                        quietL quietR noFailureL noFailureR totalL totalR bound
                        (\other, otherRank, subBound => observe other otherRank (lteSuccRight subBound)) providerRank
                        (compose (replace {p = LT lower} (justInjective (trans (sym ownRank) declared)) strictly) below)))
                    gotR))) )))
  where
    0 compose : {a, b, c : Nat} -> LTE a b -> LTE b c -> LTE a c
    compose LTEZero _ = LTEZero
    compose (LTESucc l) (LTESucc r) = LTESucc (compose l r)
