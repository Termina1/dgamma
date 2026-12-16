module DGamma.CP5L3R33ActualPremises

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7CheckedWordCapital
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R14CrossedProtocol
import DGamma.CP5L3R14RankGraph
import DGamma.CP5L3R14CatalogRank
import DGamma.CP5L3R14SignatureRankListed
import DGamma.CP5L3R14StrictIfRanked
import DGamma.CP5L3R14TagFromStep
import DGamma.CP5L3R14VoidKeyProtocol
import DGamma.CP5L3R14CrossedCatalog
import DGamma.CP5L3R14CrossedRankGraph
import DGamma.CP5L3R14CrossedRankRows
import DGamma.CP5L3R14RankGraphEdge
import DGamma.CP5L3R14SignatureRank
import DGamma.CP5L3R14TagSignature
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R14RecoveryActor
import DGamma.CP5L3R14RecoveryActorSound
import DGamma.CP5L3R15Cursor
import DGamma.CP5L3R17CursorPrefix
import DGamma.CP5L3R19CP3Premises
import DGamma.CP5L3R21BirthCut
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R33ActualChildDiscipline
import DGamma.CP5L3R33ActualFork
import DGamma.CP5L3R33ActualIndependence
import DGamma.CP5L3R33EndReadback
import DGamma.CP5L3R33ExtendRankedPrefix
import DGamma.CP5L3R33LeftBirthPrefix
import DGamma.CP5L3R33LeftRecoveries
import DGamma.CP5L3R33NoParentRecovery
import DGamma.CP5L3R33RecoveryWord
import DGamma.CP5L3R33ReplaceDisciplineTail
import DGamma.CP5L3R33ReplaceRecoveryTail
import DGamma.CP5L3R33RetiredFork
import DGamma.CP5L3R33RootRanks
import Data.List
import Data.List.Elem
import Data.List.Quantifiers
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| All fourteen production CP3 premises on these exact tapes. Assemble
||| left discipline from its checked birth cut and actual ranked prefix,
||| then replace only its final suffix to construct the right discipline.
public export
0 l3r33ActualPremises : L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) l3r14CrossedProtocol
  (DPair.fst (DPair.snd (l3r21RetainedReach True))) (rightTape l3r33ActualFork)
l3r33ActualPremises = case l3r33LeftBirthPrefix of
  (_ ** (native, split)) => case l3r33RootRanks of
    (rank0, rank4) => case l3r33EndReadback of
      (_, _, quietL, quietR, healthyL, healthyR, _, _, _, _, _, _) =>
        build l3r14CrossedProtocol l3r33ActualFork (DPair.snd (DPair.snd (l3r21RetainedReach True)))
          (replace {p = RegistrationDiscipline l3r14CrossedProtocol (the (DecEq Nat) %search)} split
            (l3r33ExtendRankedPrefix l3r14CrossedProtocol native
              [(Refl, \_ => rank0), (Refl, \_ => rank4), (Refl, \_ => ()), (Refl, \_ => ()), (Refl, \_ => ())]
              l3r33ActualChildDiscipline)) (fst l3r33LeftRecoveries)
          quietL quietR healthyL healthyR (l3r33ActualIndependence (the (DecEq Void) %search))
  where
    0 none : (parent, count : Nat) -> Not (Elem (Just parent) (replicate count Nothing))
    none _ 0 member = uninhabited member
    none _ (S _) Here impossible
    none parent (S k) (There later) = none parent k later

    0 build : {word : List (Action Nat Void (const Unit) Unit Void)} ->
      {endL : SystemState Nat Void (const Unit) Unit Void} ->
      {left : Transitions (MkSystemState () emptyContext) endL} ->
      (protocol : RegistrationProtocol Void (const Unit) Unit Void) ->
      (forked : L3R33RetiredFork left) ->
      L3R7CheckedWord (the (DecEq Nat) %search) (the (DecEq Void) %search) word left ->
      RegistrationDiscipline protocol (the (DecEq Nat) %search) left ->
      (0 readback : l3r33RecoveryWord left = replicate 10 Nothing) ->
      (0 quietL : quiet @{the (DecEq Nat) %search} @{the (DecEq Void) %search} endL = True) ->
      (0 quietR : quiet @{the (DecEq Nat) %search} @{the (DecEq Void) %search} (afterRetire forked) = True) ->
      (0 healthyL : noFailedFibers endL = True) -> (0 healthyR : noFailedFibers (afterRetire forked) = True) ->
      (TraceIndependent Nat Void Unit Void (const Unit) (the (DecEq Void) %search) left,
       TraceIndependent Nat Void Unit Void (const Unit) (the (DecEq Void) %search) (rightTape forked)) ->
      L3R19CP3Premises (the (DecEq Nat) %search) (the (DecEq Void) %search) protocol left (rightTape forked)
    build {left} protocol (MkL3R33RetiredFork source _ prior oldTail _ _ splitL afterRetirement fires right splitR checkedRight)
      checkedLeft leftDisc readback quietL quietR healthyL healthyR (indepL, indepR) =
        case l3r7CheckedWordCapital checkedLeft of
          (alignmentL, componentsL) => case l3r7CheckedWordCapital checkedRight of
            (alignmentR, componentsR) => MkL3R19CP3Premises alignmentL alignmentR leftDisc
              (replace {p = RegistrationDiscipline protocol (the (DecEq Nat) %search)} (sym splitR)
                (rightDisc (Fired (the (DecEq Nat) %search) (the (DecEq Void) %search) (ORetire 2) ORetireTag fires) Refl))
              Refl Refl quietL quietR healthyL healthyR componentsL componentsR indepL indepR
      where
        0 rightDisc : (edge : Transition source afterRetirement) -> transitionAction edge = ORetire 2 ->
          RegistrationDiscipline protocol (the (DecEq Nat) %search)
            (appendTransitions prior (MoreTransitions edge NoTransitions))
        rightDisc edge action = l3r33ReplaceDisciplineTail prior oldTail (MoreTransitions edge NoTransitions)
          (replace {p = RegistrationDiscipline protocol (the (DecEq Nat) %search)} (sym splitL) leftDisc)
          (\parent => l3r33ReplaceRecoveryTail prior oldTail (MoreTransitions edge NoTransitions)
            (replace {p = NoParentRecovery parent} (sym splitL) (l3r33NoParentRecovery parent left
              (\occurs => none parent 10 (replace {p = Elem (Just parent)} readback occurs))))
            (NoParentRecoveryStep edge NoTransitions (\recovers => case trans (sym (flag action))
              (l3r14RecoveryActorSound edge recovers) of Refl impossible) NoParentRecoveryEnd))
          (RegistrationDisciplineStep edge NoTransitions (rewrite action in ()) RegistrationDisciplineEnd)
          where
            0 flag : transitionAction edge = ORetire 2 ->
              l3r14RecoveryActor (transitionAction edge) (transitionTag edge) = Nothing
            flag exact = rewrite exact in Refl
