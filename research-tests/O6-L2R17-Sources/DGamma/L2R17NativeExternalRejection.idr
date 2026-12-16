module DGamma.L2R17NativeExternalRejection

import Builtin
import Prelude.Types
import Prelude.Interfaces
import Prelude.Basics
import Prelude.Num
import Prelude.EqOrd
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Metatheory
import DGamma.CP3
import DGamma.L2R2SmallStates
import DGamma.L2R10OrdinalData
import DGamma.L2R16AnchorTrace
import DGamma.L2R16AnchorStates
import DGamma.L2R17TwinsNative
import DGamma.L2R17ExternalWord
import Data.DPair
import Data.Bool
import Data.List
import Data.List.Elem
import Data.Maybe
import Data.Nat
import Decidable.Equality
import Decidable.Equality.Core
import Decidable.Decidable

%default total
%unbound_implicits off

||| Read the root words of the two ACTUAL reached ten-edge traces from X6.
||| No statement about LocatedOpenEpisodeBlock or replay capital is used.
public export
0 twinsRootBirthWords :
  (rootBirthWord (snd (twinsSegment False 0 10)),
   rootBirthWord (snd (twinsSegment True 0 10))) = ([4, 5], [5, 4])
twinsRootBirthWords = Refl

||| Native-only refutation on these two exact runs. A claimed production
||| external-input match would identify two different first root births.
||| This does not inhabit SanctionedBlocks or any replay/safety premise.
public export
0 twinsExternalOrderRejected :
  SameExternalOrchestration (fst fixtureDictionaries)
    (snd (twinsSegment False 0 10)) (snd (twinsSegment True 0 10)) -> Void
twinsExternalOrderRejected relation =
  reject (trans (sym (cong fst twinsRootBirthWords))
    (trans (sameExternalRootBirthWord relation) (cong snd twinsRootBirthWords)))
  where
    0 reject : (the (List Nat) [4, 5] = [5, 4]) -> Void
    reject Refl impossible
