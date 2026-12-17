module DGamma.L2R70OriginalReleased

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
import DGamma.L2R65ReleasedEpisode
import DGamma.L2R66CertifiedReleasedEpisode
import DGamma.L2R66RosterHasName
import DGamma.L2R70OriginalArrival
import DGamma.L2R70OriginalNameAbsent
import DGamma.L2R70OriginalTrueClear

%default total
%unbound_implicits off

||| Produce owner6 Begin, Child7 birth, the actual owner Finish, and the
||| child's Retire/Remove on the genuine original publisher continuation.
export
0 originalReleased : (life : PublishedRootLife 5 False (publishingRootCut 2)) -> ReleasedEpisode (pubEnd life) (pubCell life)
originalReleased life = certifiedReleasedEpisode (originalArrival life)
  (originalTrueClear life (originalArrival life))
  (trans (publicationForeignRow life 7 sevenFive) (originalNameAbsent 7 Refl))
  where
    0 sevenFive : Not (the Nat 7 = 5)
    sevenFive Refl impossible
