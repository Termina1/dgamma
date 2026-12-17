module DGamma.CP5ExactPhysicalUndo

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactOwnerUndo
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalPrograms
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R64ProgramWord
import DGamma.Effects
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Shared interpretation of a literal native cursor includes its yield,
||| not only its forward. These are total paper iterator maps on full Γ,
||| not evaluations of native actions at hypothetical cuts.
public export
0 ExactUndoCursorCompatible :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  NameBijection name -> ExactPhysicalRealization ne ke left sl el -> ExactPhysicalRealization ne ke right sr er -> Type
ExactUndoCursorCompatible {left} {right} {sl} {sr} {el} {er} rho ml mr =
  (fl : L3R61Forward left) -> (fr : L3R61Forward right) ->
  renameForward rho (forwardActor fl) = forwardActor fr -> exactCursorCode fl = exactCursorCode fr -> (s, x : gamma) ->
  yieldAtLetter el (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml) fl) s x =
  yieldAtLetter er (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr) fr) s x

export
0 exactPhysicalProgramsAt :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (rho : NameBijection name) -> (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  ExactCursorCompatible rho ml mr -> ExactUndoCursorCompatible rho ml mr ->
  (actor : name) -> {component : Component key value world error} ->
  {start : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {wl : List (L3R61Forward left)} -> {wr : List (L3R61Forward right)} ->
  L3R64ProgramWord ne ke actor component start [] wl ->
  L3R64ProgramWord ne ke (renameForward rho actor) component start [] wr ->
  ExactPaperProgram el er
    (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) wl)
    (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr)
exactPhysicalProgramsAt _ _ _ _ _ _ (L3R64WordEnd _ _ _ _) (L3R64WordEnd _ _ _ _) = EndExactProgram
exactPhysicalProgramsAt _ _ _ _ _ _ (L3R64WordEnd _ _ _ _) (L3R64WordHead _ _ _ _ _ _ _ _ _) impossible
exactPhysicalProgramsAt _ _ _ _ _ _ (L3R64WordHead _ _ _ _ _ _ _ _ _) (L3R64WordEnd _ _ _ _) impossible
exactPhysicalProgramsAt rho ml mr coherent sameUndo actor
    (L3R64WordHead ne ke _ component {step} {rest} {view = vl} {undo = ul} atL nativeL stampL eqL tailL)
    (L3R64WordHead _ _ _ _ {view = vr} {undo = ur} atR nativeR stampR eqR tailR) =
  rewrite eqL in rewrite eqR in
  NextExactProgram
    (coherent (MkL3R61Forward ne ke actor component vl step rest atL ul (L3R61Matched ne ke actor atL component vl step rest ul nativeL) stampL)
      (MkL3R61Forward ne ke (renameForward rho actor) component vr step rest atR ur
        (L3R61Matched ne ke (renameForward rho actor) atR component vr step rest ur nativeR) stampR) Refl Refl)
    (sameUndo (MkL3R61Forward ne ke actor component vl step rest atL ul (L3R61Matched ne ke actor atL component vl step rest ul nativeL) stampL)
      (MkL3R61Forward ne ke (renameForward rho actor) component vr step rest atR ur
        (L3R61Matched ne ke (renameForward rho actor) atR component vr step rest ur nativeR) stampR) Refl Refl)
    (exactPhysicalProgramsAt rho ml mr coherent sameUndo actor tailL tailR)
