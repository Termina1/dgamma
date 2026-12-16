module DGamma.L2R101CursorControls

import Data.List
import Data.Maybe
import DGamma.Calculus
import DGamma.L2R93PacketSlot

%default total
%unbound_implicits off

||| Expected requests remaining from a slot cursor, omitting ChildBirth.
||| The Child action and empty payload are observed separately at birth.
public export
cursorControls : Maybe PacketSlot -> List (Action Nat Bool (\_ => Unit) Unit String, RuleTag)
cursorControls Nothing = []
cursorControls (Just ChildBirth) = [(LBegin 2, LBeginTag), (LAdvance 2, LFinishTag), (ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
cursorControls (Just OwnerBegin) = [(LBegin 2, LBeginTag), (LAdvance 2, LFinishTag), (ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
cursorControls (Just OwnerFinish) = [(LAdvance 2, LFinishTag), (ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
cursorControls (Just ChildRetire) = [(ORetire 5, ORetireTag), (ORemove 5, ORemoveTag)]
cursorControls (Just ChildRemove) = [(ORemove 5, ORemoveTag)]
