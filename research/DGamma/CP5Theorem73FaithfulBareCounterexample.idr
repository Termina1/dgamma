module DGamma.CP5Theorem73FaithfulBareCounterexample

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalControlIndependence
import DGamma.CP5CanonicalPaperCounterexample
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5GeneratedOrchestrationPaired
import DGamma.CP5L3R64MappedProjectedCut
import DGamma.CP5NativeEpisodeAlignment
import DGamma.CP5NativeEpisodeProjectedAlignment
import DGamma.CP5NativeReplayFromTrace
import DGamma.CP5Theorem73Bare
import DGamma.CP5Theorem73BareInputs
import DGamma.Effects
import DGamma.Metatheory

%default total
%unbound_implicits off

private
0 tape : (crossed : Bool) -> Transitions controlStart (certifiedFinal (controlExecution crossed))
tape crossed = certifiedTrace (controlExecution crossed)

||| H2 even holds with the words in strict order: both contain only ORetire 1.
export
0 crossedGeneratedWord : (crossed : Bool) -> generatedControlNameWord id controlNames (tape crossed) = [(False, 1)]
crossedGeneratedWord = controlGeneratedNameWord

export
0 crossedGeneratedOrchestration : SameGeneratedOrchestrationUnder identityNameBijection controlNames (tape False) (tape True)
crossedGeneratedOrchestration = replace
  {p = Permutation (generatedControlNameWord id controlNames (tape False))}
  (trans (crossedGeneratedWord False) (sym (crossedGeneratedWord True))) PermutationDone

private
0 controlQuiet : (crossed : Bool) -> quiet @{controlNames} @{noKeys} (certifiedFinal (controlExecution crossed)) = True
controlQuiet crossed = cong fst (controlEndpointFacts crossed)

private
0 controlHealthy : (crossed : Bool) -> noFailedFibers (certifiedFinal (controlExecution crossed)) = True
controlHealthy crossed = cong (fst . snd) (controlEndpointFacts crossed)

private
0 controlAligned : (crossed : Bool) -> AlignedTransitions Nat Void Bool Void (const Unit) controlNames noKeys (tape crossed)
controlAligned crossed = alignControlWord {word = controlWord crossed} (controlLabels crossed)

private
0 unequalAmbient : worldState (certifiedFinal (controlExecution False)) =
  worldState (certifiedFinal (controlExecution True)) -> Void
unequalAmbient equal = case trans (sym (at False)) (trans equal (at True)) of
  Refl impossible
  where
    0 at : (crossed : Bool) -> worldState (certifiedFinal (controlExecution crossed)) = crossed
    at crossed = cong (snd . snd . snd) (controlEndpointFacts crossed)

||| Even allowing the output to choose any birth/endpoint map is insufficient.
||| The exact-original-effects consequence of an accepted order-free bundle
||| would give False = True. No deletion, schedule selection, or particular
||| choice of the output maps is used in this contradiction.
export
0 crossedOutputRefuted :
  (inputs : SameOrchestrationModuloGenerated controlNames noKeys (tape False) (tape True)) ->
  (0 paired : GeneratedOrchestrationPaired Nat Void Bool Void (const Unit) controlNames
    (tape False) (tape True) (generatedGenerationBijection inputs)) -> Void
crossedOutputRefuted inputs paired = unequalAmbient (cutAmbient (nativeOriginalProjectedCut inputs
  (MkNativeEpisodeInputs (replay False) (replay True)
    (controlUniqueNames False) (controlUniqueNames True) paired)))
  where
    0 replay : (crossed : Bool) -> ReplayInvariantBundle Nat Void Bool Void (const Unit) controlProtocol controlNames noKeys (tape crossed)
    replay crossed = nativeReplayFromTrace controlNames noKeys controlProtocol (tape crossed)
      (controlAligned crossed) (controlDiscipline crossed) Refl Refl
      (controlQuiet crossed) (controlHealthy crossed)
      (certifiedTotality (controlExecution crossed)) (controlIndependent crossed)

||| This rejects raw-name H2, not Lemma 56. The name bijection that matches
||| the registration positions swaps 1 and 2, whereas the generated command
||| addresses 1 in both runs. These are different orchestration inputs when
||| compared under the bijection induced by the two actual registration trees.
export
0 faithfulBareInputDerivationRefuted : Not (FaithfulBareInputDerivation Nat Void Bool Void (const Unit))
faithfulBareInputDerivationRefuted derive =
  case derive controlNames noKeys controlProtocol (tape False) (tape True) Refl Refl
    (controlAligned False) (controlAligned True) (controlUniqueNames False) (controlUniqueNames True)
    (controlDiscipline False) (controlDiscipline True)
    (certifiedTotality (controlExecution False)) (certifiedTotality (controlExecution True))
    (controlIndependent False) (controlIndependent True)
    (controlQuiet False) (controlQuiet True) (controlHealthy False) (controlHealthy True)
    (sameExternalInputs controlSameInputs) (controlRegistrationsTaken False) (controlRegistrationsTaken True)
    identityNameBijection crossedGeneratedOrchestration of
      (inputs ** paired) => crossedOutputRefuted inputs paired

private
0 readControlWord : {0 first, end : ControlState} -> {0 trace : Transitions first end} ->
  {0 labels : List ControlAction} -> RunsControlWord labels trace ->
  orchestrationWord id trace = orchestrationActions id labels
readControlWord ControlEnd = Refl
readControlWord (ControlNext _ _ label rest) = rewrite label in
  cong (keepOrchestrationLetter (orchestrationLetter id _)) (readControlWord rest)

||| Literal chronology, including the relative order of root and generated
||| commands. The child O-Inserts are the two faithful registering iterations.
export
0 crossedFullWord : (crossed : Bool) ->
  orchestrationWord id (tape crossed) = [OInsert 0 Root rootControl, ORetire 1]
crossedFullWord False = readControlWord (controlLabels False)
crossedFullWord True = readControlWord (controlLabels True)

export
0 crossedSameOrchestrationWord : SameOrchestrationWordUnder identityNameBijection (tape False) (tape True)
crossedSameOrchestrationWord = trans (crossedFullWord False) (sym (crossedFullWord True))

||| A bare χ need not match generated births. Here the identity satisfies the
||| whole word, but the registrar exchanges the two names between positions.
||| No output bundle exists even if allowed to choose maps other than χ.
export
0 fullWordInputDerivationRefuted : Not (FullWordInputDerivation Nat Void Bool Void (const Unit))
fullWordInputDerivationRefuted derive =
  case derive controlNames noKeys controlProtocol (tape False) (tape True) Refl Refl
    (controlAligned False) (controlAligned True) (controlUniqueNames False) (controlUniqueNames True)
    (controlDiscipline False) (controlDiscipline True)
    (certifiedTotality (controlExecution False)) (certifiedTotality (controlExecution True))
    (controlIndependent False) (controlIndependent True)
    (controlQuiet False) (controlQuiet True) (controlHealthy False) (controlHealthy True)
    (controlRegistrationsTaken False) (controlRegistrationsTaken True)
    identityNameBijection crossedSameOrchestrationWord of
      (inputs ** paired) => crossedOutputRefuted inputs paired
