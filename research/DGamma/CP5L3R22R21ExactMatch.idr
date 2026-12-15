module DGamma.CP5L3R22R21ExactMatch

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RegistrationTree
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22PairedNativeScan
import DGamma.CP5L3R22R21Aligned
import DGamma.CP5L3R22R21EventDescriptor
import DGamma.CP5L3R22R21PairedScan
import DGamma.CP5L3R22R21ScanReadback
import DGamma.CP5L3R22ResolveSurvivingMatch
import DGamma.CP5L3R22SurvivingMatch
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| Resolve from the indicated side using its real scanner query. The entire
||| peer word is known to be singleton, so any returned match is pinned here
||| without proof-token equality, a raw map lookup, or a new candidate search.
public export
0 l3r22R21ExactMatch : (fromRight : Bool) ->
  L3R22SurvivingMatch (the (DecEq Nat) %search) (snd l3r21FixedMaps)
    (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))
    (l3r22R21EventDescriptor False) (l3r22R21EventDescriptor True)
l3r22R21ExactMatch fromRight = choose fromRight
  where
    0 only : {item, head : RegistrationEvent Nat Void Unit Void (const Unit)} -> Elem item [head] -> item = head
    only Here = Refl
    only (There absent) = absurd absent

    PairType : RegistrationEvent Nat Void Unit Void (const Unit) -> RegistrationEvent Nat Void Unit Void (const Unit) -> Type
    PairType = L3R22SurvivingMatch (the (DecEq Nat) %search) (snd l3r21FixedMaps)
      (DPair.fst (DPair.snd (l3r21RetainedReach False))) (DPair.fst (DPair.snd (l3r21RetainedReach True)))

    0 choose : Bool -> PairType (l3r22R21EventDescriptor False) (l3r22R21EventDescriptor True)
    choose False = case fst (l3r22ResolveSurvivingMatch l3r22R21PairedScan
      (fst (l3r22R21Aligned False)) (fst (l3r22R21Aligned True))) (l3r22R21EventDescriptor False)
      (replace {p = Elem (l3r22R21EventDescriptor False)} (sym (fst l3r22R21ScanReadback)) Here) of
        (peer ** (found, matched)) => replace {p = PairType (l3r22R21EventDescriptor False)}
          (only (replace {p = Elem peer} (snd l3r22R21ScanReadback) found)) matched
    choose True = case snd (l3r22ResolveSurvivingMatch l3r22R21PairedScan
      (fst (l3r22R21Aligned False)) (fst (l3r22R21Aligned True))) (l3r22R21EventDescriptor True)
      (replace {p = Elem (l3r22R21EventDescriptor True)} (sym (snd l3r22R21ScanReadback)) Here) of
        (peer ** (found, matched)) => replace {p = \e => PairType e (l3r22R21EventDescriptor True)}
          (only (replace {p = Elem peer} (fst l3r22R21ScanReadback) found)) matched
