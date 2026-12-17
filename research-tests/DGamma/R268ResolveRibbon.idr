module DGamma.R268ResolveRibbon

import Data.Nat
import DGamma.Calculus
import DGamma.CP3
import DGamma.R267BundleOrder
import DGamma.R268ContiguousRibbon
import DGamma.R268ImageIssue
import DGamma.R268ImageRibbon
import DGamma.R268LocateBefore

%default total
%unbound_implicits off

||| Consume R267's ordinal report in source order. The first bad pair
||| ends coverage: recover the literal first intervening edge for a gap,
||| or keep the exact order residue for a non-increase.
public export
0 r268ResolveRibbon : {name, key, world, error : Type} -> {value : key -> Type} ->
  {initial, final : SystemState name key value world error} -> (tape : Transitions initial final) ->
  {left : Nat} -> {points : List Nat} -> (ribbon : R268ImageRibbon tape (left :: points)) ->
  R267BundleOrder (left :: points) -> Either (R268ImageIssue ribbon) (R268ContiguousRibbon ribbon)
r268ResolveRibbon tape (R268ImageThen site R268ImagesEnd) R267OrderOne = Right (R268ContiguousLast site)
r268ResolveRibbon tape (R268ImageThen {at = left} site (R268ImageThen next tail)) (R267OrderGap gap _) =
  Left (R268ImagesGap site next gap (r268LocateBefore tape (S left) gap next))
r268ResolveRibbon tape (R268ImageThen site (R268ImageThen next tail)) (R267OrderRefusal order) =
  Left (R268ImagesOutOfOrder site next order)
r268ResolveRibbon tape (R268ImageThen site rest@(R268ImageThen _ _)) (R267OrderAdjacent adjacent later) =
  case r268ResolveRibbon tape rest later of
    Left issue => Left (R268IssueAfterAdjacent site adjacent issue)
    Right contig => Right (R268ContiguousNext site adjacent contig)
