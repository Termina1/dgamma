module DGamma.R253OriginalActionClass

import DGamma.CP3
import DGamma.CP5RawClosingRankSpike
import DGamma.CP5UniqueRawNameInsertions
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.Core
import DGamma.Metatheory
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
import DGamma.R253TripleActionClass
import DGamma.R45BareDiamondDisciplineCounterexamplePositive
import Data.Fin
import Data.List
import Data.List.Elem
import Decidable.Decidable
import Decidable.Equality

%default total
%unbound_implicits off

||| Inspect each original physical slot, including the actual Child3 yield
||| and the actual Root4 input. This makes no assumption on returned states.
public export
0 r253OriginalActionClass : (offset : Nat) -> (action : Action Nat R45Key R45Value Unit String) ->
  rawClosingActionAt Nat R45Key Unit String R45Value offset r252TripleTape = Just action -> R253TripleActionClass action
r253OriginalActionClass Z action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S Z)) action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S (S Z))) action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S (S (S Z)))) action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S (S (S (S Z))))) action seen = replace {p = R253TripleActionClass} (justInjective seen) ((\eq => case eq of Refl impossible), (\eq => case eq of Refl impossible))
r253OriginalActionClass ((S (S (S (S (S Z)))))) action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S (S (S (S (S (S Z))))))) action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S (S (S (S (S (S (S Z)))))))) action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S (S (S (S (S (S (S (S Z))))))))) action seen = replace {p = R253TripleActionClass} (justInjective seen) Refl
r253OriginalActionClass ((S (S (S (S (S (S (S (S (S Z)))))))))) action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S (S (S (S (S (S (S (S (S (S Z))))))))))) action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S (S (S (S (S (S (S (S (S (S (S Z)))))))))))) action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))) action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S (S (S (S (S (S (S (S (S (S (S (S (S Z)))))))))))))) action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S (S (S (S (S (S (S (S (S (S (S (S (S (S Z))))))))))))))) action seen = replace {p = R253TripleActionClass} (justInjective seen) ()
r253OriginalActionClass ((S (S (S (S (S (S (S (S (S (S (S (S (S (S (S later)))))))))))))))) action seen = case seen of Refl impossible
