module DGamma.R234MacroRestart

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.CP5O19SurfaceSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.Section3Example
import DGamma.R174O17ProvisionProtocol
import DGamma.R174O17ProvisionCollisionCandidate
import DGamma.R213RegistrationSpine
import DGamma.R213TwoProvisionPlan
import DGamma.R213TwoProvisionSanction
import DGamma.R214bPairClosed
import DGamma.R222MacroEndpoint
import DGamma.R222MacroAdjacentLayout
import DGamma.R222MacroOccurrence
import DGamma.R228R182State
import DGamma.R228R182Blocks
import DGamma.R228R182Capital
import DGamma.R228R189LegacyTwin
import DGamma.R230LegacyNominalProducer
import DGamma.R230RestoredMacroConsumer
import DGamma.R232RepairedCut
import DGamma.R234RepairedMacro
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.List
import Data.List.Elem
import Data.Nat
import Decidable.Equality

%default total
%unbound_implicits off

||| Transfer global raw-name insertion uniqueness through a typed macro
||| kernel. Equal reached names give equal original names under the same
||| inverse; equality of their original ordinals reflects back through pi.
export
0 r234MacroPreservesUniqueInsertions :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) ->
  {first, sourceFinal, reachedFinal : SystemState name key value world error} ->
  {source : Transitions first sourceFinal} -> {reached : Transitions first reachedFinal} ->
  (rho : NameBijection name) -> (pi : NameBijection Nat) ->
  MacroOccurrenceTransport name key world error value rho pi source reached ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  UniqueRawNameInsertions name key world error value nameEq keyEq reached
r234MacroPreservesUniqueInsertions {name} {key} {world} {error} {value}
  nameEq keyEq {source} {reached} rho pi edge prior = MkUniqueRawNameInsertions reflect
  where
    0 reflect : (selected : name) -> (parent, otherParent : Parent name) ->
      (component, otherComponent : Component key value world error) ->
      (left : LocatedActionOccurrence (OInsert selected parent component) reached) ->
      (right : LocatedActionOccurrence (OInsert selected otherParent otherComponent) reached) ->
      locatedActionOrdinal left = locatedActionOrdinal right
    reflect selected parent otherParent component otherComponent left right =
      case macroBackwardBirth {left = source} {right = reached} rho pi edge left of
        (earlier ** (_, _, leftGeneration)) =>
          case macroBackwardBirth {left = source} {right = reached} rho pi edge right of
            (later ** (_, _, rightGeneration)) =>
              trans (sym (renameRightInverse pi (locatedActionOrdinal left)))
                (trans (cong (renameForward pi)
                  (trans (cong generationBirthOrdinal leftGeneration)
                    (trans (uniqueInsertionPosition prior (renameBackward rho selected)
                      (macroRenameParent (renameBackward rho) parent) (macroRenameParent (renameBackward rho) otherParent)
                      component otherComponent earlier later) (sym (cong generationBirthOrdinal rightGeneration)))))
                  (renameRightInverse pi (locatedActionOrdinal right)))

||| Start the next cursor at the exact reached trace of a macro call,
||| retaining the whole selection and importing no reached-uniqueness oracle.
||| Its cursor derivation starts there; this is not an elementary swap
||| derivation from the pre-macro source.
export
0 r234RestartAtMacroResult :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  (nameEq : DecEq name) -> (keyEq : DecEq key) -> (protocol : RegistrationProtocol key value world error) ->
  {before, after : List name} -> (swap : AdjacentActorOrderSwap name before after) ->
  {initial, sourceFinal : SystemState name key value world error} -> (source : Transitions initial sourceFinal) ->
  (blocks : ActorBlockDecomposition name key world error value nameEq keyEq before source) ->
  (premises : ReplayInvariantBundle name key world error value protocol nameEq keyEq source) ->
  (safe : AdjacentActorSwapSafety name key world error value protocol nameEq keyEq swap source blocks premises) ->
  UniqueRawNameInsertions name key world error value nameEq keyEq source ->
  legacyNominalMacroResult nameEq keyEq protocol swap source blocks premises safe ->
  (accepted : legacyNominalMacroResult nameEq keyEq protocol swap source blocks premises safe **
    O19ReachedCursor name key world error value protocol nameEq keyEq (DPair.fst (DPair.snd accepted)))
r234RestartAtMacroResult nameEq keyEq protocol swap source blocks premises safe unique
  (final ** reached ** selected ** right ** left ** rho ** pi ** capital) =
    ((final ** reached ** selected ** right ** left ** rho ** pi ** capital) **
      o19InitialCursor nameEq keyEq protocol reached (Builtin.fst capital)
        (r234MacroPreservesUniqueInsertions nameEq keyEq {source} {reached} rho pi
          (macroEdgeOccurrences (Builtin.fst (Builtin.snd capital))) unique))

||| The repaired macro actually restarts the existing O19 cursor using
||| original uniqueness transported through its own returned kernel.
export
0 r234RestartRepairedMacro :
  (accepted : legacyNominalMacroResult (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
    r174ProvisionProtocol r213PairSwap (licensedTrace r213PairPlan) repairedCutDecomposition r214bPairBundle repairedCutSafety **
    O19ReachedCursor Nat ToyKey ToyRuntime String ToyValue r174ProvisionProtocol (the (DecEq Nat) %search)
      (the (DecEq ToyKey) %search) (DPair.fst (DPair.snd accepted)))
r234RestartRepairedMacro = r234RestartAtMacroResult (the (DecEq Nat) %search) (the (DecEq ToyKey) %search)
  r174ProvisionProtocol r213PairSwap (licensedTrace r213PairPlan) repairedCutDecomposition r214bPairBundle repairedCutSafety
  r213PairUnique r234RepairedMacroReturn

||| The same restart consumes the real R230 restricted legacy producer.
||| Neither call supplies an unrestricted producer or a frozen O19 body.
export
0 r234RestartLegacyMacro :
  (accepted : legacyNominalMacroResult r45NameEq r45KeyEq r45Protocol restoredSwapZeroOne
    (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle restoredIndependentSafety **
    O19ReachedCursor Nat R45Key Unit String R45Value r45Protocol r45NameEq r45KeyEq (DPair.fst (DPair.snd accepted)))
r234RestartLegacyMacro = r234RestartAtMacroResult r45NameEq r45KeyEq r45Protocol restoredSwapZeroOne
  (restoredIndependentTrace False) restoredIndependentDecomposition restoredIndependentBundle restoredIndependentSafety
  restoredIndependentUnique restoredRenamedMacro
