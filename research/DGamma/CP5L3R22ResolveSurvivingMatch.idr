module DGamma.CP5L3R22ResolveSurvivingMatch

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R22MatchDomains
import DGamma.CP5L3R22OpenMatchedCuts
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22SurvivingMatch
import DGamma.Metatheory
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| From either chronological native domain, return the actual counterpart
||| and both original marker packets. From an empty queue, the peer must be
||| a member of the other actual scanner word.
public export
0 l3r22ResolveSurvivingMatch :
  {name, key, world, error : Type} -> {value : key -> Type} ->
  {nameEq : DecEq name} -> {keyEq : DecEq key} -> {mapping : RegistrationGenerationBijection name} ->
  {firstL, finalL, firstR, finalR : SystemState name key value world error} ->
  {left : Transitions firstL finalL} -> {right : Transitions firstR finalR} ->
  {leftEnd, rightEnd : RegistrationIndexState name} ->
  (scan : L3R22PairedNativeScan nameEq mapping Z emptyRegistrationIndex left leftEnd Z emptyRegistrationIndex right rightEnd [] []) ->
  AlignedTransitions name key world error value nameEq keyEq left ->
  AlignedTransitions name key world error value nameEq keyEq right ->
  ( (eventL : RegistrationEvent name key world error value) -> Elem eventL (leftEvents scan) ->
      (eventR : RegistrationEvent name key world error value **
        (Elem eventR (rightEvents scan), L3R22SurvivingMatch nameEq mapping left right eventL eventR)),
    (eventR : RegistrationEvent name key world error value) -> Elem eventR (rightEvents scan) ->
      (eventL : RegistrationEvent name key world error value **
        (Elem eventL (leftEvents scan), L3R22SurvivingMatch nameEq mapping left right eventL eventR)) )
l3r22ResolveSurvivingMatch scan alignedL alignedR =
  ( (\eventL, memberL => case matchForward (domains scan) eventL (Right memberL) of
      (_ ** (Left empty, _)) => absurd empty
      (eventR ** (Right memberR, matched)) => (eventR ** (memberR,
        l3r22OpenMatchedCuts alignedL alignedR (nativeLeft scan) (nativeRight scan) eventL eventR memberL memberR matched))),
    (\eventR, memberR => case matchBackward (domains scan) eventR (Right memberR) of
      (_ ** (Left empty, _)) => absurd empty
      (eventL ** (Right memberL, matched)) => (eventL ** (memberL,
        l3r22OpenMatchedCuts alignedL alignedR (nativeLeft scan) (nativeRight scan) eventL eventR memberL memberR matched))) )
