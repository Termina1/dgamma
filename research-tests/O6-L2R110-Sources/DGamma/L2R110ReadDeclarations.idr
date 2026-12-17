module DGamma.L2R110ReadDeclarations

import Data.DPair
import Data.List
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Inspect exactly the declaration list used by release scanning. A
||| negative result retains its literal first key and remaining keys.
export
readDeclarations : {key, world, error : Type} -> {value : key -> Type} ->
  (comp : Component key value world error) ->
  Either (Subset (key, List key) (\keys => dependencies (componentProvisions comp) = fst keys :: snd keys))
    (Subset Unit (\_ => dependencies (componentProvisions comp) = []))
readDeclarations comp = observe (dependencies (componentProvisions comp)) Refl
  where
    observe : (keys : List key) -> (0 read : dependencies (componentProvisions comp) = keys) ->
      Either (Subset (key, List key) (\seen => dependencies (componentProvisions comp) = fst seen :: snd seen))
        (Subset Unit (\_ => dependencies (componentProvisions comp) = []))
    observe [] read = Right (Element () read)
    observe (first :: rest) read = Left (Element (first, rest) read)
