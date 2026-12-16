module DGamma.CP5L3R22R21DemandedControlClauses

import DGamma.Calculus
import DGamma.Coeffects
import DGamma.CP3
import DGamma.CP5L3R7CheckedWord
import DGamma.CP5L3R7FixtureComponents
import DGamma.CP5L3R7FixtureKey
import DGamma.CP5L3R7SiblingRenamings
import DGamma.CP5L3R21FixedMaps
import DGamma.CP5L3R21RetainedReach
import DGamma.CP5L3R21RetainedWord
import DGamma.CP5L3R22ActiveCell
import DGamma.CP5L3R22R21DemandedCell
import DGamma.CP5L3R22UnitVoidAccumulators
import DGamma.CP5L3R22VoidViews
import Data.List
import Decidable.Equality

%default total
%unbound_implicits off

||| Separate control ingredients for the two literal demanded rows. Their
||| parent follows the prescribed raw map, and their actual views and undo
||| callbacks are related at the right observational boundaries. Their
||| Active and unretired facts are in the exact lookup packets themselves.
public export
0 l3r22R21DemandedControlClauses :
  ( ParentRelatedBy (fst l3r21FixedMaps) (ChildOf 0) (ChildOf 0),
    ViewRelatedBy (fst l3r21FixedMaps) (cellView (l3r22R21DemandedCell False)) (cellView (l3r22R21DemandedCell True)),
    AccumulatorRelated (cellUndo (l3r22R21DemandedCell False)) (cellUndo (l3r22R21DemandedCell True)) )
l3r22R21DemandedControlClauses =
  ( ChildrenRelated Refl,
    l3r22VoidViews (fst l3r21FixedMaps) (dependencies (componentDependencies (l3r7FixtureComponent 3)))
      (cellView (l3r22R21DemandedCell False)) (cellView (l3r22R21DemandedCell True)),
    l3r22UnitVoidAccumulators (cellUndo (l3r22R21DemandedCell False)) (cellUndo (l3r22R21DemandedCell True)) )
