module DGamma.CP5Def19GuardReadback

import DGamma.Effects

%default total
%unbound_implicits off

||| Restrict an exact square to four operational readbacks. The two middle
||| points and both endpoints are supplied by the checker, not computed by
||| applying a historical Table-1 edge to a new origin.
public export
0 exactSquareReadback : {gamma : Type} ->
  (left, right : gamma -> gamma) -> (origin, afterLeft, afterRight, leftThenRight, rightThenLeft : gamma) ->
  ((input : gamma) -> right (left input) = left (right input)) ->
  left origin = afterLeft -> right origin = afterRight ->
  right afterLeft = leftThenRight -> left afterRight = rightThenLeft ->
  leftThenRight = rightThenLeft
exactSquareReadback left right origin afterLeft afterRight leftThenRight rightThenLeft
    commute readLeft readRight readLR readRL =
  trans (sym readLR) (trans (cong right (sym readLeft))
    (trans (commute origin) (trans (cong left readRight) readRL)))

||| Equation (19) is used only at the two read-back yield origins and at
||| the state at which the guard-legal inverse application is read. No
||| comparison of native inverses on unlicensed probes is required.
public export
0 exactInverseReadback : {gamma : Type} ->
  (iter : EffFn gamma) -> (foreign : gamma -> gamma) ->
  (origin, moved, application, originalResult, movedResult : gamma) ->
  ((input, probe : gamma) -> snd (iter (foreign input)) probe = snd (iter input) probe) ->
  foreign origin = moved ->
  snd (iter origin) application = originalResult ->
  snd (iter moved) application = movedResult -> originalResult = movedResult
exactInverseReadback iter foreign origin moved application originalResult movedResult
    stable readMove readOriginal readMoved =
  trans (sym readOriginal) (trans (sym (stable origin application))
    (trans (cong (\at => snd (iter at) application) readMove) readMoved))

||| The square law with literal Def. 19 and any two Def. 17 monoid words;
||| accumulated inverses are covered when read back as such words.
public export
0 def19SquareReadback : {gamma : Type} -> {left, right : EffFn gamma} ->
  Independent left right ->
  (f : Transformation gamma left) -> (g : Transformation gamma right) ->
  (origin, afterLeft, afterRight, leftThenRight, rightThenLeft : gamma) ->
  runTransformation f origin = afterLeft -> runTransformation g origin = afterRight ->
  runTransformation g afterLeft = leftThenRight -> runTransformation f afterRight = rightThenLeft ->
  leftThenRight = rightThenLeft
def19SquareReadback independent f g origin afterLeft afterRight leftThenRight rightThenLeft =
  exactSquareReadback (runTransformation f) (runTransformation g)
    origin afterLeft afterRight leftThenRight rightThenLeft
    (\input => sym (transformationsCommute independent f g input))
