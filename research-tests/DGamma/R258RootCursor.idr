module DGamma.R258RootCursor

import DGamma.Calculus
import DGamma.CP3
import DGamma.CP5ConfluenceLocalDiamondSpike
import DGamma.CP5O19CartesianCursorSpike
import DGamma.R239PhysicalTail
import Decidable.Equality

%default total
%unbound_implicits off

||| The crossed root lies on the cursor's actual native tape. Its original
||| position is read through the cursor's own finite derivation. The literal
||| external-input relation, bundle and uniqueness are all on that same tape.
public export
record R258RootCursor
  (name, key, world, error : Type) (value : key -> Type)
  (protocol : RegistrationProtocol key value world error) (nameEq : DecEq name) (keyEq : DecEq key)
  {initial, final : SystemState name key value world error}
  (source : Transitions initial final) (root : name) (component : Component key value world error)
  (originalOrdinal, reachedOrdinal : Nat) where
  constructor MkR258RootCursor
  rootCursor : O19ReachedCursor name key world error value protocol nameEq keyEq source
  rootSite : R239MeasuredSite (OInsert root Root component) OInsertTag reachedOrdinal (cursorTrace rootCursor)
  0 rootOriginOrdinal : locatedActionOrdinal (replayActionOrigin
    (finiteDerivationOccurrenceCorrespondence (cursorDerivation rootCursor)) (actualOccurrence rootSite)) = originalOrdinal
  0 rootLiteralExternal : SameExternalOrchestration nameEq source (cursorTrace rootCursor)
