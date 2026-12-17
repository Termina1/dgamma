module DGamma.CP5L3R25AttachStaticProvenance

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5CurrentGenerationBirthSpike
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22RetainedCut
import DGamma.CP5L3R22SurvivingMatch
import DGamma.CP5L3R23ClosingCut
import DGamma.CP5L3R23LiveResolution
import DGamma.CP5L3R24ResidentPeer
import DGamma.CP5L3R25FixedRetainedQueries
import DGamma.CP5L3R25ReadFinalRetainedPair
import DGamma.CP5L3R25StaticRetainedQueries
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| On a retained hit, both final stamp reads are tied to the returned
||| match before reading static provenance. Do not compare closing-born
||| children or put them in the fixed-map retained packet.
public export
0 l3r25AttachStaticProvenance :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {registrations : RegistrationCorrespondenceByGeneration nameEq mapping left right} ->
  (endpoint : CurrentEndpointRenaming nameEq keyEq mapping left right registrations) ->
  (scans : L3R22PairedNativeScan nameEq mapping Z emptyRegistrationIndex left (leftFinalIndex registrations)
    Z emptyRegistrationIndex right (rightFinalIndex registrations) [] []) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  L3R25FixedRetainedQueries (currentNameBijection endpoint) scans ->
  L3R25StaticRetainedQueries (currentNameBijection endpoint) scans
l3r25AttachStaticProvenance {nameEq} {registrations} endpoint scans alignedL alignedR (fromLeft, fromRight) =
  ( \actor, stamp, found => case fromLeft actor stamp found of
      L3R23LiveRoot origin external => L3R23LiveRoot origin external
      L3R23LiveClosing origin generated closing => L3R23LiveClosing origin generated closing
      L3R23LiveRetained origin event member cut sameChild sameParent sameComponent exact
        (peer ** (peerMember, match, living, forward)) =>
          L3R23LiveRetained origin event member cut sameChild sameParent sameComponent exact
            (peer ** match ** (peerMember, living, forward,
              trans (cong (renameBackward (currentNameBijection endpoint)) (sym forward))
                (renameLeftInverse (currentNameBijection endpoint) actor),
              l3r25ReadFinalRetainedPair endpoint scans alignedL alignedR match
                (trans (cong (\key => lookupCurrentGeneration @{nameEq} key (leftFinalGenerations registrations)) sameChild)
                  (trans found (cong Just (sym exact)))) (fst living))),
    \actor, stamp, found => case fromRight actor stamp found of
      L3R23LiveRoot origin external => L3R23LiveRoot origin external
      L3R23LiveClosing origin generated closing => L3R23LiveClosing origin generated closing
      L3R23LiveRetained origin event member cut sameChild sameParent sameComponent exact
        (peer ** (peerMember, match, living, backward)) =>
          L3R23LiveRetained origin event member cut sameChild sameParent sameComponent exact
            (peer ** match ** (peerMember, living, backward,
              trans (cong (renameForward (currentNameBijection endpoint)) (sym backward))
                (renameRightInverse (currentNameBijection endpoint) actor),
              l3r25ReadFinalRetainedPair endpoint scans alignedL alignedR match (fst living)
                (trans (cong (\key => lookupCurrentGeneration @{nameEq} key (rightFinalGenerations registrations)) sameChild)
                  (trans found (cong Just (sym exact)))))) )
