module DGamma.CP5L3R23FollowStamp

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22ExtendLiveScan
import DGamma.CP5L3R23FirstStampedRemove
import DGamma.CP5L3R23StampStep
import DGamma.Metatheory
import Decidable.Equality

%default total
%unbound_implicits off

||| Follow a scan from an actual split of an aligned original tape. Keep
||| reflecting source presence from the growing empty-origin prefix. The
||| only exit before the final same-stamp read is the first checked removal.
public export
0 l3r23FollowStamp :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, current, finalState : SystemState name key value world error} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {whole : Transitions initial finalState} ->
  {site, last : Nat} -> {live, finalLive : GenerationEnvironment name} ->
  (child : name) -> (stamp : RegistrationGeneration name) ->
  AlignedTransitions name key world error value nameEq keyEq whole ->
  (prior : Transitions initial current) -> {rest : Transitions current finalState} ->
  appendTransitions prior rest = whole ->
  GenerationTraceScan nameEq Z [] prior site live ->
  GenerationTraceScan nameEq site live rest last finalLive ->
  lookupCurrentGeneration @{nameEq} child live = Just stamp ->
  Either (lookupCurrentGeneration @{nameEq} child finalLive = Just stamp)
    (L3R23FirstStampedRemove nameEq child stamp site live rest)
l3r23FollowStamp child stamp aligned prior split beforeScan GenerationTraceScanEnd atSource = Left atSource
l3r23FollowStamp {name} {key} {world} {error} {value} {nameEq} {keyEq} {current} {site} {live}
  child stamp aligned prior split beforeScan (GenerationTraceScanStep {middle} edge rest next) atSource =
    case alignedAppendSplit prior (MoreTransitions edge rest)
      (replace {p = AlignedTransitions name key world error value nameEq keyEq} (sym split) aligned) of
        (beforeAligned, AlignedStep action tag checked _ _) =>
          case currentFiberFromEmptyScan name key world error value nameEq keyEq prior site live
            beforeScan beforeAligned child stamp atSource of
              (cell ** present) => case l3r23StampStep nameEq keyEq child stamp site live current middle cell present atSource
                action tag (checkedActionProjects nameEq keyEq action current middle tag checked) of
                  Right removed => Right (L3R23RemoveHere (Fired nameEq keyEq action tag checked) rest atSource removed)
                  Left (same, notRemoved) => case l3r22ExtendLiveScan prior beforeScan (Fired nameEq keyEq action tag checked) rest of
                    (extended ** (appended, _, extendedScan)) =>
                      case l3r23FollowStamp child stamp aligned extended (trans appended split) extendedScan next same of
                        Left finalStamp => Left finalStamp
                        Right later => Right (L3R23RemoveLater (Fired nameEq keyEq action tag checked) rest atSource notRemoved later)
