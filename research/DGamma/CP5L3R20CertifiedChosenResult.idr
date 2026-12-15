module DGamma.CP5L3R20CertifiedChosenResult

import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R13CrossedAcceptedA9
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R19ChosenConfluenceResult
import DGamma.CP5L3R19CrossedCP3Premises
import DGamma.CP5L3R19PatchRejection
import DGamma.CP5L3R19SiblingPatchedIdentity
import DGamma.CP5L3R19SiblingPatchedMap
import DGamma.CP5L3R20CertifiedExtensionExact
import DGamma.CP5L3R20CertifiedSiblingBatch
import DGamma.CP5L3R20ExtendCheckedBatch
import DGamma.CP5L3R20PatchedCP3Control
import DGamma.CP5L3R20PatchedCP3Legacy
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.Calculus
import DGamma.Coeffects
import Data.Nat
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| The result's own chosen map is the successful output of extension
||| on the certified batch. The result retains both directional scopes;
||| both computed raw directions have all-name identity readbacks.
public export
0 l3r20CertifiedChosenResult :
  (result : L3R19ChosenConfluenceResult Nat Void Unit Void (const Unit) l3r14CrossedProtocol
    (the (DecEq Nat) %search) (the (DecEq Void) %search) (DPair.fst (l3r12CrossedSameInputs False True)) **
    ( l3r20ExtendCheckedBatch (the (DecEq Nat) %search) (fst l3r7SiblingRenamings)
        isZero isZero l3r20CertifiedSiblingBatch = Right (chosen (chosenControl result)),
      (actor : Nat) -> ( renameForward (chosen (chosenControl result)) actor = actor,
                         renameBackward (chosen (chosenControl result)) actor = actor ) ))
l3r20CertifiedChosenResult = case l3r20PatchedCP3Control of
  (_, _, (result ** selected)) =>
    (result **
      (trans l3r20CertifiedExtensionExact (cong Right (sym selected)),
       \actor => (trans (cong (\raw => renameForward raw actor) selected) (fst (l3r19SiblingPatchedIdentity actor)),
                  trans (cong (\raw => renameBackward raw actor) selected) (snd (l3r19SiblingPatchedIdentity actor)))))
