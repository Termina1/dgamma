module DGamma.L2R39PairActivity

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R38ActualCapital45
import DGamma.L2R38ActualRoot45
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38PairedRoot45Cells
import DGamma.L2R39RosterActivity
import Data.DPair
import Data.List
import Data.List.Elem
import Decidable.Equality

%default total
%unbound_implicits off

||| A proposition on the two endpoint states owned by one exact paired run.
||| Its witnesses must check the executable predicates in each state.
public export
0 PairActivity : Root45Evidence -> Type
PairActivity (_ ** _ ** _ ** run ** stage ** _) =
  (n : Nat) -> (0 member : Elem n [0,3,4,5]) ->
  ((supportedActiveAt @{fst fixtureDictionaries} n (afterOriginalLeaf (root5InRoot45 stage)) = True,
    installedAt @{fst fixtureDictionaries} n (afterOriginalLeaf (root5InRoot45 stage)) = True),
   (supportedActiveAt @{fst fixtureDictionaries} n (afterReachedLeaf (root5InRoot45 stage)) = True,
    installedAt @{fst fixtureDictionaries} n (afterReachedLeaf (root5InRoot45 stage)) = True))

||| Each side's actual observations supply its own checks, not transport
||| along an equality of registry lists or a target-state oracle.
export
0 pairedActivity : (0 evidence : Root45Evidence) -> PairActivity evidence
pairedActivity (_ ** _ ** _ ** run ** stage ** _) = \n, member =>
  (root45RosterActivity (afterOriginalLeaf (root5InRoot45 stage)) (originalRoot45Cells run stage) n member,
   root45RosterActivity (afterReachedLeaf (root5InRoot45 stage)) (reachedRoot45Cells run stage) n member)

||| This application uses the actual R38 integrated pair, not a second run.
export
0 actualIntegratedEndpointActivity : PairActivity actualIntegratedRoot45
actualIntegratedEndpointActivity = pairedActivity actualIntegratedRoot45
