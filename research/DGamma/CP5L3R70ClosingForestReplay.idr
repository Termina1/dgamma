module DGamma.CP5L3R70ClosingForestReplay

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ConfluenceCanonicalSortSpike
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5ConfluenceRenamingCompositionSpike
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R13OriginalReplaySuffix
import DGamma.CP5L3R70ClosingForest
import DGamma.CP5L3R70ClosingForestCanonical
import DGamma.CP5L3R70ClosingForestCanonicalAgreement
import DGamma.CP5L3R70ClosingForestInputs
import DGamma.CP5L3R70ClosingForestProtocol
import DGamma.CP5L3R70ClosingForestReduction
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

0 forestAgreementAtAcceptedMap :
  (left : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace False)) ->
  (right : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace True)) ->
  SystemEquivalentByRenaming Nat Void Unit Void (const Unit) forestNames forestKeys (expectedBridgeBijection forestInputs)
    (canonicalFinal (canonicalSchedule left)) (canonicalFinal (canonicalSchedule right))
forestAgreementAtAcceptedMap left right =
  replace {p = \raw => SystemEquivalentByRenaming Nat Void Unit Void (const Unit) forestNames forestKeys raw
    (canonicalFinal (canonicalSchedule left)) (canonicalFinal (canonicalSchedule right))}
    (sym forestInputMap) (forestCanonicalAgreement left right)

0 forestEmptySupportContradiction : (actor : Nat) ->
  isSupported {name = Nat} {key = Void} {value = const Unit} {world = Unit} {error = Void}
    @{forestNames} @{forestKeys} actor (forestFinal False) = True -> Void
forestEmptySupportContradiction actor yes = case trans (sym (forestUnsupported False actor)) yes of Refl impossible

0 forestIdentityBridge :
  (left : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace False)) ->
  (right : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace True)) ->
  ReplayedCanonicalEndpointBridge Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys
    (forestTrace False) (forestTrace True) forestInputs left (canonicalTrace (canonicalSchedule left))
    (identityActionRegistrationReplayCorrespondence (canonicalTrace (canonicalSchedule left))) right
forestIdentityBridge left right = case forestAgreementAtAcceptedMap left right of
  MkSystemEquivalentByRenaming ambient tables controls =>
    MkReplayedCanonicalEndpointBridge ambient tables controls
      (\birth, supported => void (forestEmptySupportContradiction (generationName (registrationGeneration birth)) supported))

||| The counterexample does not obstruct canonical convergence. Replay is
||| the exact left canonical tape, and the two canonical endpoints agree in
||| effects and controls at the accepted map. Supply all actual O21 inputs.
export
0 forestReplay :
  (left : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace False)) ->
  (right : IndependentCanonicalSchedule Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys (forestTrace True)) ->
  L3R13OriginalReplaySuffix Nat Void Unit Void (const Unit) forestProtocol forestNames forestKeys
    (forestTrace False) (forestTrace True) forestInputs left right
forestReplay left right = L3R13ReplaySuffix
  (acceptedDeletionScannerCapitalSpike forestNames forestKeys forestProtocol (forestTrace False) (forestTrace True)
    forestInputs left right)
  (canonicalFinal (canonicalSchedule left)) (canonicalTrace (canonicalSchedule left))
  (identityRelationalReplayCorrespondence (canonicalTrace (canonicalSchedule left)))
  (relationalReplayEndpointReflexiveSpike forestNames forestKeys (canonicalFinal (canonicalSchedule left))
    (replayFinalWellFormed (canonicalReplayPremises left)))
  (identityActionRegistrationReplayCorrespondence (canonicalTrace (canonicalSchedule left)))
  (forestIdentityBridge left right)
