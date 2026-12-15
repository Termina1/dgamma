module DGamma.R250SourceDiscipline

import DGamma.Core
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import DGamma.R250NativeCuts
import DGamma.R250NativeEdges
import DGamma.R250CommonPrefix
import DGamma.R250SourceTrace
import DGamma.R250SourceChildBirth
import DGamma.R250SourceYield
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| The registered child survives without any parent recovery. Discharge
||| the exact suffix evidence, not the retired branch of the old fixture.
public export
0 r250SourceDiscipline : RegistrationDiscipline r45Protocol r45NameEq r250SourceTrace
r250SourceDiscipline =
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
    0 noRecovery : NoParentRecovery 0 (afterRegistration (fst r250SourceChildBirth))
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
