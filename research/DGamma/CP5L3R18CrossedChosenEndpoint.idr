module DGamma.CP5L3R18CrossedChosenEndpoint

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7FixtureReach
import DGamma.CP5L3R7FixtureWord
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R12CrossedSameInputs
import DGamma.CP5L3R16CrossedEndpointIdentity
import DGamma.CP5L3R18ChosenEndpoint
import DGamma.CP5L3R18ClosingRow
import DGamma.CP5L3R18CrossedClosingSiblingRows
import DGamma.CP5L3R18SiblingToIdentityScope
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Use the original crossed historical tree, not the alternative identity
||| inputs. The result chooses the R16 identity raw bijection on that tree,
||| with actual endpoint equivalence and exact scope in both directions.
public export
0 l3r18CrossedChosenEndpoint :
  (result : L3R18ChosenEndpoint (the (DecEq Nat) %search) (the (DecEq Void) %search)
    (DPair.fst (l3r12CrossedSameInputs False True)) ** chosen result = identityNameBijection)
l3r18CrossedChosenEndpoint = observed (l3r12CrossedSameInputs False True)
  where
    0 observed :
      (seen : (inputs : SameOrchestrationModuloGenerated (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst (DPair.snd (l3r7FixtureReach False))) (DPair.fst (DPair.snd (l3r7FixtureReach True))) **
        (generatedGenerationBijection inputs = snd l3r7SiblingRenamings,
         currentNameBijection (endpointRenaming inputs) = fst l3r7SiblingRenamings))) ->
      (result : L3R18ChosenEndpoint (the (DecEq Nat) %search) (the (DecEq Void) %search)
        (DPair.fst seen) ** chosen result = identityNameBijection)
    observed (inputs ** (_, fixed)) = case l3r18CrossedClosingSiblingRows False True (generatedRegistrationTree inputs) of
      (leftOne, rightOne, leftTwo, rightTwo) => case l3r18SiblingToIdentityScope leftOne rightOne leftTwo rightTwo of
        (fwd, bwd) =>
          (MkL3R18ChosenEndpoint identityNameBijection
            (\actor => case fwd actor of
              Left same => Left (trans same (sym (cong (\raw => renameForward raw actor) fixed)))
              Right closing => Right closing)
            (\actor => case bwd actor of
              Left same => Left (trans same (sym (cong (\raw => renameBackward raw actor) fixed)))
              Right closing => Right closing)
            (l3r16CrossedEndpointIdentity False True (generatedRegistrationTree inputs)) ** Refl)
