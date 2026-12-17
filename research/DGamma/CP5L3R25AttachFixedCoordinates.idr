module DGamma.CP5L3R25AttachFixedCoordinates

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23LiveResolution
import DGamma.CP5L3R24PairedResidentQueries
import DGamma.CP5L3R24ResidentPeer
import DGamma.CP5L3R25BackwardRetainedCoordinate
import DGamma.CP5L3R25FixedRetainedQueries
import DGamma.CP5L3R25ForwardRetainedCoordinate
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Consume the exact R24 bilateral queries, adding coordinates only to a
||| retained arm. In particular no map is selected for a closing-born hit.
public export
0 l3r25AttachFixedCoordinates :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  (endpoint : CurrentEndpointRenaming nameEq keyEq mapping left right registrations) ->
  (scans : L3R22PairedNativeScan nameEq mapping Z emptyRegistrationIndex left (leftFinalIndex registrations)
    Z emptyRegistrationIndex right (rightFinalIndex registrations) [] []) ->
  L3R24PairedResidentQueries scans -> L3R25FixedRetainedQueries (currentNameBijection endpoint) scans
l3r25AttachFixedCoordinates endpoint scans (fromLeft, fromRight) =
  ( \actor, stamp, found => case fromLeft actor stamp found of
      L3R23LiveRoot origin external => L3R23LiveRoot origin external
      L3R23LiveClosing origin generated closing => L3R23LiveClosing origin generated closing
      L3R23LiveRetained origin event member cut sameChild sameParent sameComponent exact
        (peer ** (peerMember, match, living)) =>
          L3R23LiveRetained origin event member cut sameChild sameParent sameComponent exact
            (peer ** (peerMember, match, living,
              l3r25ForwardRetainedCoordinate endpoint scans actor stamp found event peer member exact
                (retainedMatch match) living)),
    \actor, stamp, found => case fromRight actor stamp found of
      L3R23LiveRoot origin external => L3R23LiveRoot origin external
      L3R23LiveClosing origin generated closing => L3R23LiveClosing origin generated closing
      L3R23LiveRetained origin event member cut sameChild sameParent sameComponent exact
        (peer ** (peerMember, match, living)) =>
          L3R23LiveRetained origin event member cut sameChild sameParent sameComponent exact
            (peer ** (peerMember, match, living,
              l3r25BackwardRetainedCoordinate endpoint scans actor stamp found event peer member exact
                (retainedMatch match) living)) )
