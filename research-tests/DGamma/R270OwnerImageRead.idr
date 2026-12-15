module DGamma.R270OwnerImageRead

import Data.List
import DGamma.Calculus
import DGamma.CP3
import DGamma.R268AppendReadWord
import DGamma.R268ImageRibbon
import DGamma.R268JoinCuts
import DGamma.R268NativeCut
import DGamma.R268ReadWord
import DGamma.R268RibbonWord
import DGamma.R269RibbonCoincides
import DGamma.R270RibbonCoverage

%default total
%unbound_implicits off

||| Coverage and a literal image read at the same dependent owner cut.
||| The combined read uses those very two segments; it is not replay.
public export
record R270OwnerImageRead
  {name, key, world, error : Type} {value : key -> Type}
  {initial, final : SystemState name key value world error} {tape : Transitions initial final}
  {at : Nat} (outer : R268NativeCut tape at) {ownerWord : List (Action name key value world error, RuleTag)}
  (ownerRead : R268ReadWord (cutBack outer) ownerWord) {points : List Nat}
  (ribbon : R268ImageRibbon tape points) where
  constructor MkR270OwnerImageRead
  0 exactCoverage : R270RibbonCoverage (at + transitionCount (cutFront (readSplit ownerRead))) ribbon
  0 exactBoundary : R269RibbonCoincides (r268JoinCuts outer (readSplit ownerRead)) ribbon
  imageRead : R268ReadWord (cutBack (readSplit ownerRead)) (r268RibbonWord ribbon)
  joinedRead : R268ReadWord (cutBack outer) (ownerWord ++ r268RibbonWord ribbon)
  0 joinedExact : joinedRead = r268AppendReadWord ownerRead imageRead
