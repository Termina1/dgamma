module DGamma.R252TripleUnique

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R251ChildEpisode
import DGamma.R251FinishEpisode
import DGamma.R251ParentEpisode
import DGamma.R251RootLeading
import DGamma.R251SerialEpisode
import DGamma.R252ThirdRootGap
import DGamma.R252TripleAfterRoots
import DGamma.R252TripleCut
import DGamma.R252TripleEpisodes
import DGamma.R252TripleTails
import DGamma.R252TripleTape
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Every located insertion reads back to its physical birth position on
||| the exact tape. In particular the new Root4 has native ordinal eight.
public export
0 r252TripleUnique : UniqueRawNameInsertions Nat R45Key Unit String R45Value r45NameEq r45KeyEq r252TripleTape
r252TripleUnique = MkUniqueRawNameInsertions
  (\actor, lp, rp, lc, rc, left, right => trans (atBirth actor (locatedActionOrdinal left)
    (rawInsertionNameAtLocated Nat R45Key Unit String R45Value r252TripleTape actor lp lc left))
    (sym (atBirth actor (locatedActionOrdinal right)
      (rawInsertionNameAtLocated Nat R45Key Unit String R45Value r252TripleTape actor rp rc right))))
  where
    birth : Nat -> Nat
    birth Z = 0
    birth (S Z) = 1
    birth (S (S Z)) = 2
    birth (S (S (S Z))) = 4
    birth (S (S (S (S Z)))) = 8
    birth (S (S (S (S (S farther))))) = 0

    0 atBirth : (actor, ordinal : Nat) ->
      rawInsertionNameAt Nat R45Key Unit String R45Value ordinal r252TripleTape = Just actor -> ordinal = birth actor
    atBirth actor Z seen = cong birth (justInjective seen)
    atBirth actor (S Z) seen = cong birth (justInjective seen)
    atBirth actor (S (S Z)) seen = cong birth (justInjective seen)
    atBirth actor (S (S (S Z))) seen = case seen of Refl impossible
    atBirth actor (S (S (S (S Z)))) seen = cong birth (justInjective seen)
    atBirth actor (S (S (S (S (S Z))))) seen = case seen of Refl impossible
    atBirth actor (S (S (S (S (S (S Z)))))) seen = case seen of Refl impossible
    atBirth actor (S (S (S (S (S (S (S Z))))))) seen = case seen of Refl impossible
    atBirth actor (S (S (S (S (S (S (S (S Z)))))))) seen = cong birth (justInjective seen)
    atBirth actor (S (S (S (S (S (S (S (S (S Z))))))))) seen = case seen of Refl impossible
    atBirth actor (S (S (S (S (S (S (S (S (S (S Z)))))))))) seen = case seen of Refl impossible
    atBirth actor (S (S (S (S (S (S (S (S (S (S (S Z))))))))))) seen = case seen of Refl impossible
    atBirth actor (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) seen = case seen of Refl impossible
    atBirth actor (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))) seen = case seen of Refl impossible
    atBirth actor (S (S (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))))) seen = case seen of Refl impossible
    atBirth actor (S (S (S (S (S (S (S (S (S (S (S (S (S (S (S farther))))))))))))))) seen = case seen of Refl impossible
