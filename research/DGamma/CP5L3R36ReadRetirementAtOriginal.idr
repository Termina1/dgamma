module DGamma.CP5L3R36ReadRetirementAtOriginal

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5GeneratedOrchestrationMatched
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R18ResidentBirth
import DGamma.CP5L3R36ExactOriginalTape
import DGamma.CP5L3R36ReadResidentRetirement
import DGamma.CP5L3R36ResidentFullScan
import DGamma.CP5L3R36ResidentRetirePacket
import DGamma.CP5L3R36RetirementAtOriginal
import Decidable.Equality

%default total
%unbound_implicits off

||| Reify one actual R18 resident row at the original tape index used by
||| A9. The source of a True bit is produced by B's neutral reader.
public export
0 l3r36ReadRetirementAtOriginal :
  {nameEq : DecEq Nat} -> {keyEq : DecEq Void} ->
  {word : List (Action Nat Void (const Unit) Unit Void)} ->
  {first, end : SystemState Nat Void (const Unit) Unit Void} -> {tape : Transitions first end} ->
  {protocol : RegistrationProtocol Void (const Unit) Unit Void} ->
  {origin : L3R15Cursor nameEq keyEq word end} ->
  {live : GenerationEnvironment Nat} -> {child, site, parent, parentSite, slot, tag : Nat} ->
  {component : Component Void (const Unit) Unit Void} ->
  (the (start : SystemState Nat Void (const Unit) Unit Void ** Transitions start end)
    (cutState origin ** cutTape origin)) = (first ** tape) ->
  L3R18ResidentBirth protocol origin live child site parent parentSite slot tag component ->
  (finalCell : Fiber Nat Void (const Unit) Unit Void) ->
  lookupFiber @{nameEq} child (registry end) = Just finalCell ->
  L3R36RetirementAtOriginal nameEq keyEq tape live child (MkRegistrationGeneration child site) finalCell
l3r36ReadRetirementAtOriginal {nameEq} {keyEq} {origin} {live} {child} {site} exact resident finalCell atFinal =
  l3r36ExactOriginalTape origin exact
    (\_, original => L3R36RetirementAtOriginal nameEq keyEq original live child (MkRegistrationGeneration child site) finalCell)
    (MkL3R36RetirementAtOriginal (fst (l3r7CheckedWordCapital (cutWord origin)))
      (finalOrdinal resident) (l3r36ResidentFullScan resident) (sameStamp resident) atFinal locate)
  where
    0 locate : retired finalCell = True ->
      (packet : LocatedGeneratedOrchestration Nat Void Unit Void (const Unit) nameEq (cutTape origin) **
        (generatedRemoval packet = False, generatedCurrent packet = MkRegistrationGeneration child site, generatedActor packet = child))
    locate applied = case l3r36ReadResidentRetirement resident finalCell atFinal of
      Left (retirement, _) => l3r36ResidentRetirePacket resident retirement
      Right (_, clean) => case trans (sym clean) applied of Refl impossible
