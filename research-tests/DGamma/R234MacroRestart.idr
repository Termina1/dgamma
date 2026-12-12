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
