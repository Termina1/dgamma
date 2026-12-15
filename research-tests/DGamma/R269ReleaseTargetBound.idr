module DGamma.R269ReleaseTargetBound

import Control.Relation
import Data.Nat

%default total
%unbound_implicits off

public export
0 r269ReleaseTargetBound : {pending, image, original, boundary : Nat} ->
  LT pending boundary -> LT original boundary ->
  Either (S image = original, LT image pending) (image = original, LT pending image) -> LT image boundary
r269ReleaseTargetBound pendingRoom _ (Left (_, crossed)) = transitive crossed (lteSuccLeft pendingRoom)
r269ReleaseTargetBound _ sourceRoom (Right (same, _)) = replace {p = \slot => LT slot boundary} (sym same) sourceRoom
