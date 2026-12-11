module DGamma.R223LockstepOccurrence

import DGamma.Calculus
import DGamma.CP3
import DGamma.Metatheory
import DGamma.R223Lockstep
import DGamma.R221PhysicalOccurrence
import DGamma.R222MacroOccurrence
import DGamma.R222MacroEndpoint
import Data.Fin
import Decidable.Equality

%default total
%unbound_implicits off

||| Both occurrences are read from the paired native spines, with their own
||| prefixes, transitions, suffixes and decomposition equations. The index is
||| a physical ordinal, not merely an actor or a label that may occur twice.
public export
record LockstepSite
  (name, key, world, error : Type) (value : key -> Type)
  {first, leftEnd, rightEnd : SystemState name key value world error}
  (left : Transitions first leftEnd) (right : Transitions first rightEnd)
  (point : Nat) where
  constructor MkLockstepSite
  leftSiteLabel : Action name key value world error
  rightSiteLabel : Action name key value world error
  leftSite : LocatedActionOccurrence leftSiteLabel left
  rightSite : LocatedActionOccurrence rightSiteLabel right
  0 leftAtPoint : locatedActionOrdinal leftSite = point
  0 rightAtPoint : locatedActionOrdinal rightSite = point
  0 sameSiteLabel : leftSiteLabel = rightSiteLabel
  0 sameSiteTag : transitionTag (locatedTransition leftSite) = transitionTag (locatedTransition rightSite)
  0 sameSiteBefore : actionBeforeState leftSite = actionBeforeState rightSite
  0 sameSiteAfter : actionAfterState leftSite = actionAfterState rightSite
