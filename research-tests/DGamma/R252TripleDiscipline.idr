module DGamma.R252TripleDiscipline

import DGamma.Calculus
import DGamma.CalculusChecks
import DGamma.Coeffects
import DGamma.Core
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R213RegistrationSpine
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R251ChildEpisode
import DGamma.R251FinishEpisode
import DGamma.R251ParentEpisode
import DGamma.R251ReadJust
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
import Data.Maybe
import Decidable.Equality
import Decidable.Decidable

%default total
%unbound_implicits off

||| Root licenses at their actual sites, the real opened-parent yield,
||| and a fresh no-recovery scan of the entire changed suffix.
public export
0 r252TripleDiscipline : RegistrationDiscipline r45Protocol r45NameEq r252TripleTape
r252TripleDiscipline =
  RegistrationDisciplineStep _ _ (0 ** Refl) (
  RegistrationDisciplineStep _ _ (1 ** Refl) (
  RegistrationDisciplineStep _ _ (1 ** Refl) (
  RegistrationDisciplineStep _ _ () (
  RegistrationDisciplineStep _ _ (MkParentRegistrationYield r45ParentBegun Refl r45YieldingStep [] id EmptyView
      Refl Here 0 1 Refl Refl 0 Refl Refl,
    ParentDoesNotRecover (fst (r251ReadJust (scanNoParentRecovery @{r45NameEq} 0 afterBirth) Refl))) (
  RegistrationDisciplineStep _ _ () (
  RegistrationDisciplineStep _ _ () (
  RegistrationDisciplineStep _ _ () (
  RegistrationDisciplineStep _ _ (1 ** Refl) (
  RegistrationDisciplineStep _ _ () (
  RegistrationDisciplineStep _ _ () (
  RegistrationDisciplineStep _ _ () (
  RegistrationDisciplineStep _ _ () (
  RegistrationDisciplineStep _ _ () (
  RegistrationDisciplineStep _ _ () RegistrationDisciplineEnd))))))))))))))
  where
    0 afterBirth : Transitions (r250Cut 5) (r252TripleCut 7)
    afterBirth = MoreTransitions (r250NativeEdge 5)
      (MoreTransitions (beginTransition (episodeBegin r251ChildEpisode))
        (appendTransitions (episodeBody r251ChildEpisode) (appendTransitions r252ThirdRootGap (fst r252TripleTails))))
