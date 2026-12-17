module DGamma.CP5ExactPhysicalPrograms

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5ExactGuardLegal
import DGamma.CP5ExactOwnerComparison
import DGamma.CP5ExactOwnerWords
import DGamma.CP5ExactPhysicalWords
import DGamma.CP5L3R61Capture
import DGamma.CP5L3R61Forward
import DGamma.CP5L3R61Partition
import DGamma.CP5L3R64ProgramWord
import DGamma.Effects
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

public export
data ExactCursorCode : (key : Type) -> (value : key -> Type) -> (world, error : Type) -> Type where
  MkExactCursorCode : {key : Type} -> {value : key -> Type} -> {world, error : Type} ->
    (component : Component key value world error) ->
    List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component)) ->
    ExactCursorCode key value world error

||| Read the literal current code. In particular, two different stages
||| sharing a registration tag are not identified by the tag alone.
public export
0 exactCursorCode : {name, key, world, error : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  L3R61Forward whole -> ExactCursorCode key value world error
exactCursorCode label = MkExactCursorCode (forwardComponent label) (forwardStep label :: forwardRest label)

||| Shared interpretation only of the same single literal cursor at
||| corresponding owner names. No equality of whole histories, reached
||| states, or even the forward words of an episode is asserted here.
public export
0 ExactCursorCompatible :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  NameBijection name -> ExactPhysicalRealization ne ke left sl el -> ExactPhysicalRealization ne ke right sr er -> Type
ExactCursorCompatible {left} {right} {sl} {sr} {el} {er} rho ml mr =
  (fl : L3R61Forward left) -> (fr : L3R61Forward right) ->
  renameForward rho (forwardActor fl) = forwardActor fr -> exactCursorCode fl = exactCursorCode fr -> (s : gamma) ->
  letterForward el (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml) fl) s =
  letterForward er (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr) fr) s

0 exactSelectedUnique : {name, gamma : Type} -> {stage : name -> Type} -> {actor : name} ->
  {word, sl, sr, cl, cr : List (ExactLetter name gamma stage)} ->
  ExactOwnerPartition actor word sl cl -> ExactOwnerPartition actor word sr cr -> sl = sr
exactSelectedUnique ExactPartitionNil ExactPartitionNil = Refl
exactSelectedUnique (ExactPartitionOwn {head} _ tl) (ExactPartitionOwn _ tr) = cong (head ::) (exactSelectedUnique tl tr)
exactSelectedUnique (ExactPartitionOwn own _) (ExactPartitionOther apart _) = void (apart own)
exactSelectedUnique (ExactPartitionOther apart _) (ExactPartitionOwn own _) = void (apart own)
exactSelectedUnique (ExactPartitionOther _ tl) (ExactPartitionOther _ tr) = exactSelectedUnique tl tr

export
0 exactPhysicalSelection : {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {first, last : SystemState name key value world error} -> {whole : Transitions first last} ->
  {stage : name -> Type} -> (ne : DecEq name) -> (actor : name) ->
  (encode : SystemState name key value world error -> gamma) ->
  (stageAt : (label : L3R61Forward whole) -> stage (forwardActor label)) ->
  {word, selected, complement : List (L3R61Forward whole)} -> L3R61Partition actor word selected complement ->
  selectExactOwner ne actor (map (exactPhysicalLetter {stage} encode stageAt) word) = map (exactPhysicalLetter {stage} encode stageAt) selected
exactPhysicalSelection {stage} ne actor encode stageAt {word} partitioned =
  exactSelectedUnique (exactStablePartition ne actor (map (exactPhysicalLetter {stage} encode stageAt) word))
    (exactPhysicalPartition encode stageAt partitioned)

||| The actual completed programs read from the respective native rows
||| give length agreement and pointwise forward equality, despite having
||| different captured origins. Compatibility is needed head by head only.
export
0 exactPhysicalProgramEffects :
  {name, key, world, error, gamma : Type} -> {value : key -> Type} ->
  {ne : DecEq name} -> {ke : DecEq key} -> {initial, finalL, finalR : SystemState name key value world error} ->
  {left : Transitions initial finalL} -> {right : Transitions initial finalR} -> {sl, sr : name -> Type} ->
  {el : (actor : name) -> sl actor -> EffFn gamma} -> {er : (actor : name) -> sr actor -> EffFn gamma} ->
  (rho : NameBijection name) -> (ml : ExactPhysicalRealization ne ke left sl el) -> (mr : ExactPhysicalRealization ne ke right sr er) ->
  ExactCursorCompatible rho ml mr -> (actor : name) -> {component : Component key value world error} ->
  {start : List (StepEffect key value world error (dependencies (componentDependencies component)) (componentProvisions component))} ->
  {wl : List (L3R61Forward left)} -> {wr : List (L3R61Forward right)} ->
  L3R64ProgramWord ne ke actor component start [] wl ->
  L3R64ProgramWord ne ke (renameForward rho actor) component start [] wr ->
  (length (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) wl) =
    length (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr),
   (s : gamma) -> runExactLetters el (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) wl) s =
    runExactLetters er (map (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)) wr) s)
exactPhysicalProgramEffects _ _ _ _ _ (L3R64WordEnd _ _ _ _) (L3R64WordEnd _ _ _ _) = (Refl, \_ => Refl)
exactPhysicalProgramEffects _ _ _ _ _ (L3R64WordEnd _ _ _ _) (L3R64WordHead _ _ _ _ _ _ _ _ _) impossible
exactPhysicalProgramEffects _ _ _ _ _ (L3R64WordHead _ _ _ _ _ _ _ _ _) (L3R64WordEnd _ _ _ _) impossible
exactPhysicalProgramEffects {sl} {sr} {el} {er} rho ml mr coherent actor
    (L3R64WordHead ne ke _ component {step} {rest} {view = vl} {undo = ul} {letters = ll} atL nativeL stampL eqL tailL)
    (L3R64WordHead _ _ _ _ {view = vr} {undo = ur} {letters = lr} atR nativeR stampR eqR tailR) =
  rewrite eqL in rewrite eqR in
  case exactPhysicalProgramEffects rho ml mr coherent actor tailL tailR of
    (count, continues) => (cong S count, \s =>
      trans (cong (runExactLetters el (map (exactPhysicalLetter {stage = sl} (encodePhysical ml) (stageAtPhysical ml)) ll))
        (coherent (MkL3R61Forward ne ke actor component vl step rest atL ul (L3R61Matched ne ke actor atL component vl step rest ul nativeL) stampL)
          (MkL3R61Forward ne ke (renameForward rho actor) component vr step rest atR ur
            (L3R61Matched ne ke (renameForward rho actor) atR component vr step rest ur nativeR) stampR) Refl Refl s))
        (continues (letterForward er (exactPhysicalLetter {stage = sr} (encodePhysical mr) (stageAtPhysical mr)
          (MkL3R61Forward ne ke (renameForward rho actor) component vr step rest atR ur
            (L3R61Matched ne ke (renameForward rho actor) atR component vr step rest ur nativeR) stampR)) s)))
