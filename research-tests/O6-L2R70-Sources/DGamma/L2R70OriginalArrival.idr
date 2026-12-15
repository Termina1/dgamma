module DGamma.L2R70OriginalArrival

import Data.Fin
import Data.List
import Decidable.Equality
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.L2R10OrdinalData
import DGamma.L2R53NativePublisher
import DGamma.L2R53ReadySource
import DGamma.L2R65OwnerArrival
import DGamma.L2R65PublicationForeignRow
import DGamma.L2R66CertifiedOwnerArrival
import DGamma.L2R66OldRootControls
import DGamma.L2R66OldRootForeignRow
import DGamma.L2R66RosterHasName
import DGamma.L2R70OriginalControls
import DGamma.L2R70OriginalNameAbsent

%default total
%unbound_implicits off

||| Perform the native Root6 insert after the source-side Root4 controls.
||| Name freshness comes from the original base and the intervening edges.
export
0 originalArrival : (life : PublishedRootLife 5 False (publishingRootCut 2)) -> OwnerArrival (pubEnd life) (pubCell life)
originalArrival life = certifiedOwnerArrival life (originalControls life)
  (trans (oldRootForeignRow (originalControls life) 6 sixFour)
    (trans (publicationForeignRow life 6 sixFive) (originalNameAbsent 6 Refl)))
  where
    0 sixFour : Not (the Nat 6 = 4)
    sixFour Refl impossible

    0 sixFive : Not (the Nat 6 = 5)
    sixFive Refl impossible
