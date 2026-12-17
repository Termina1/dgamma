module DGamma.R250PairedDiscipline

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250RightFirstCuts
import DGamma.R250MovedSuffix
import DGamma.R250PairedTape
import Data.Fin
import Data.List
import Data.List.Elem
import Data.Maybe
import Decidable.Equality
import DGamma.R250SourceTrace
import DGamma.R250SourceChildBirth
import DGamma.R250SourceYield
import DGamma.R250SourceDiscipline
import DGamma.R250PairedBirth

%default total
%unbound_implicits off

||| Both native histories are disciplined at their own indices. The
||| right child birth has the exact already checked R45 parent iterator;
||| each actual remaining tag excludes entering that parent's recovery.
public export
0 r250PairedDiscipline : (side : Bool) -> RegistrationDiscipline r45Protocol r45NameEq (r250PairedTape side)
r250PairedDiscipline False = r250SourceDiscipline
r250PairedDiscipline True =
  RegistrationDisciplineStep _ _ (0 ** Refl)
    (RegistrationDisciplineStep _ _ (1 ** Refl)
      (RegistrationDisciplineStep _ _ (1 ** Refl)
        (RegistrationDisciplineStep _ _ ()
          (RegistrationDisciplineStep _ _ (r250SourceYield, ParentDoesNotRecover noRecovery)
            (RegistrationDisciplineStep _ _ ()
              (RegistrationDisciplineStep _ _ ()
                (RegistrationDisciplineStep _ _ ()
                  (RegistrationDisciplineStep _ _ ()
                  (RegistrationDisciplineStep _ _ ()
                  (RegistrationDisciplineStep _ _ ()
                  (RegistrationDisciplineStep _ _ () RegistrationDisciplineEnd)))))))))))
  where
    0 noRecovery : NoParentRecovery 0 (afterRegistration (fst (r250PairedBirth True)))
    noRecovery =
      NoParentRecoveryStep _ _ (\recovery => case recovery of
        ParentLeaves Refl impossible
        ParentDivertsBefore Refl impossible
        ParentDivertsAfter same Refl impossible
        ParentRaises same Refl impossible)
        (NoParentRecoveryStep _ _ (\recovery => case recovery of
          ParentLeaves Refl impossible
          ParentDivertsBefore Refl impossible
          ParentDivertsAfter Refl tag impossible
          ParentRaises Refl tag impossible)
          (NoParentRecoveryStep _ _ (\recovery => case recovery of
            ParentLeaves Refl impossible
            ParentDivertsBefore Refl impossible
            ParentDivertsAfter Refl tag impossible
            ParentRaises Refl tag impossible)
            (NoParentRecoveryStep _ _ (\recovery => case recovery of
              ParentLeaves Refl impossible
              ParentDivertsBefore Refl impossible
              ParentDivertsAfter Refl tag impossible
              ParentRaises Refl tag impossible)
              (NoParentRecoveryStep _ _ (\recovery => case recovery of
                ParentLeaves Refl impossible
                ParentDivertsBefore Refl impossible
                ParentDivertsAfter Refl tag impossible
                ParentRaises Refl tag impossible)
              (NoParentRecoveryStep _ _ (\recovery => case recovery of
                ParentLeaves Refl impossible
                ParentDivertsBefore Refl impossible
                ParentDivertsAfter Refl tag impossible
                ParentRaises Refl tag impossible)
              (NoParentRecoveryStep _ _ (\recovery => case recovery of
                ParentLeaves Refl impossible
                ParentDivertsBefore Refl impossible
                ParentDivertsAfter Refl tag impossible
                ParentRaises Refl tag impossible)
                NoParentRecoveryEnd))))))
