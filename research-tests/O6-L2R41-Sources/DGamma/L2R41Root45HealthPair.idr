module DGamma.L2R41Root45HealthPair

import Builtin
import Prelude.Basics
import Prelude.Types
import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.L2R10OrdinalData
import DGamma.L2R30ReleaseRoutes
import DGamma.L2R35LeafSuffix
import DGamma.L2R38ExactAppend
import DGamma.L2R38ReturnedRoot4At
import DGamma.L2R38ActualRoot45
import DGamma.L2R38PairedRoot45Cells
import DGamma.L2R38ActualCapital45
import DGamma.L2R41Root45Health
import Data.DPair
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| The four genuine semantic endpoint checks, indexed by a single R38
||| integration (not the older fully released two-child R33 specimen).
public export
0 Root45HealthAt : Root45Evidence -> Type
Root45HealthAt (_ ** _ ** _ ** _ ** stage ** _) =
  ((quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (afterOriginalLeaf (root5InRoot45 stage)) = True,
    noFailedFibers (afterOriginalLeaf (root5InRoot45 stage)) = True),
   (quiet @{fst fixtureDictionaries} @{snd fixtureDictionaries} (afterReachedLeaf (root5InRoot45 stage)) = True,
    noFailedFibers (afterReachedLeaf (root5InRoot45 stage)) = True))

||| The original and returned endpoints each use their OWN Root45Cells.
export
0 checkRoot45HealthPair : (0 evidence : Root45Evidence) -> Root45HealthAt evidence
checkRoot45HealthPair (_ ** _ ** _ ** run ** stage ** _) =
  (root45RegistryChecks (afterOriginalLeaf (root5InRoot45 stage)) (originalRoot45Cells run stage),
   root45RegistryChecks (afterReachedLeaf (root5InRoot45 stage)) (reachedRoot45Cells run stage))

||| Closed application to the exact original/returned BA integration.
export
0 actualRoot45Healthy : Root45HealthAt actualIntegratedRoot45
actualRoot45Healthy = checkRoot45HealthPair actualIntegratedRoot45
