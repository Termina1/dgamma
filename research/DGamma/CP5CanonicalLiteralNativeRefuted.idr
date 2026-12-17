module DGamma.CP5CanonicalLiteralNativeRefuted

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP4SupportQuiescence
import DGamma.CP5CanonicalControlIndependence
import DGamma.CP5CanonicalGuardEndpointRefuted
import DGamma.CP5CanonicalPaperCounterexample
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

private
0 controlQuiet : (crossed : Bool) -> quiet @{controlNames} @{noKeys} (certifiedFinal (controlExecution crossed)) = True
controlQuiet crossed = cong fst (controlEndpointFacts crossed)

private
0 controlHealthy : (crossed : Bool) -> noFailedFibers (certifiedFinal (controlExecution crossed)) = True
controlHealthy crossed = cong (fst . snd) (controlEndpointFacts crossed)

||| The original swapped-draw example, with the same literal root insertion
||| and the same literal generated ORetire, supplies ALL actual positive CP3
||| hypotheses, including arbitrary-origin native TraceIndependent. There is
||| no endpoint equivalence for any name map, even without any demand on the
||| sorting or other intermediate evidence.
export
0 literalNativeEndpointRefuted : Not (GuardPreservingEndpointGoal Nat Void (const Unit) Bool Void)
literalNativeEndpointRefuted goal = case goal controlNames noKeys controlProtocol controlStart
  (certifiedFinal (controlExecution False)) (certifiedFinal (controlExecution True))
  (certifiedTrace (controlExecution False)) (certifiedTrace (controlExecution True))
  (alignControlWord {word = controlWord False} (controlLabels False))
  (alignControlWord {word = controlWord True} (controlLabels True))
  (controlDiscipline False) (controlDiscipline True) Refl Refl
  (controlQuiet False) (controlQuiet True) (controlHealthy False) (controlHealthy True)
  (certifiedTotality (controlExecution False)) (certifiedTotality (controlExecution True))
  (controlIndependent False) (controlIndependent True) controlSameInputs of
    (tree ** endpoint) => noRenamingRepairsControlEndpoints tree
      (currentNameBijection (endpointRenaming controlSameInputs)) endpoint

export
0 literalNativeConfluenceRefuted : Not (confluenceTheorem Nat Void (const Unit) Bool Void)
literalNativeConfluenceRefuted theorem = literalNativeEndpointRefuted (nativeConfluenceImpliesEndpoint theorem)
