module DGamma.L2R68AttachmentSeedScan

import Data.List
import DGamma.Calculus
import DGamma.Coeffects

%default total
%unbound_implicits off

||| Necessary observational condition, not a recognizer for attachment.
||| A lifecycle action ends the current run of orchestration; only a
||| root insertion with a nonempty declaration can mark a seed.
public export
attachmentSeedStep : {name, key, world, error : Type} -> {value : key -> Type} ->
  Bool -> Action name key value world error -> Bool
attachmentSeedStep prior (OInsert _ Root comp) = case dependencies (componentProvisions comp) of
  [] => prior
  _ :: _ => True
attachmentSeedStep prior (OInsert _ (ChildOf _) _) = prior
attachmentSeedStep prior (ORetire _) = prior
attachmentSeedStep prior (ORemove _) = prior
attachmentSeedStep _ (LBegin _) = False
attachmentSeedStep _ (LAdvance _) = False
attachmentSeedStep _ (LDivert _) = False
attachmentSeedStep _ (LLeave _) = False
attachmentSeedStep _ (LUnload _) = False
