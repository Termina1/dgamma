module DGamma.CP5L3R70ClosingForestA9

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7ExecuteWord
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R13AssemblePhysicalA9
import DGamma.CP5L3R13ControlHead
import DGamma.CP5L3R13ControlRoster
import DGamma.CP5L3R13ControlRowTransport
import DGamma.CP5L3R13UseObservedControlRows
import DGamma.CP5L3R70ClosingForest
import Data.List.Elem
import Data.Maybe
import Decidable.Equality

%default total
%unbound_implicits off

0 forestControls : (side : Bool) -> l3r13ControlRoster forestNames 0 [] (forestTrace side) =
  [(8, False, MkRegistrationGeneration 3 6), (9, False, MkRegistrationGeneration 2 3)]
forestControls False = Refl
forestControls True = Refl

0 forestSameControls : (side, other : Bool) ->
  L3R13ControlRowTransport (generationForward identityRegistrationGenerationBijection)
    (l3r13ControlRoster forestNames 0 [] (forestTrace side))
    (l3r13ControlRoster forestNames 0 [] (forestTrace other))
forestSameControls side other = l3r13UseObservedControlRows
  {stampMap = generationForward identityRegistrationGenerationBijection}
  (forestControls side) (forestControls other) (\(position, kind, generation), member => member)

||| The actual generated controls agree in kind, current generation,
||| multiplicity and order; this is not just agreement of raw command words.
export
0 forestA9 : GeneratedOrchestrationMatched Nat Void Unit Void (const Unit) forestNames
  (forestTrace False) (forestTrace True) identityRegistrationGenerationBijection
forestA9 = l3r13AssemblePhysicalA9 forestNames (forestTrace False) (forestTrace True)
  identityRegistrationGenerationBijection (forestSameControls False True) (forestSameControls True False)
