module DGamma.L2R72PacketRestoreFailure

import Data.Fin

%default total
%unbound_implicits off

||| Stage of a refused restoration. The insertion trial itself retains
||| the exact lookup/evaluator evidence; packet and suffix indices are local.
public export
data PacketRestoreFailure = EarlierNamePresent | EarlierCheckRejected | PacketCheckFailed (Fin 5) | SuffixCheckFailed Nat
