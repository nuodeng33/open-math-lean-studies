import SevenVolumeChunk
import SevenVolumeListFold
namespace ChapterSixVolume
 def volumeStep (n m:Nat) : Nat→Nat→Nat :=
  let rows:=slots.map (rowData n m)
  fun acc k=>if extra n k then
    let (p,g):=rows.foldl (stepRow n k) (U,0)
    acc+g+(if m=24 then 48*p else 0)
  else acc
 attribute [local irreducible] List.range List.range' List.foldl
 theorem chunk_as_fold (n m s len acc:Nat) : chunk n m s len acc =
    (List.range' s len).foldl (volumeStep n m) acc := rfl
 theorem contribution_as_fold (n m:Nat) : contribution n m =
    (List.range 288).foldl (volumeStep n m) 0 := rfl
 attribute [local irreducible] volumeStep chunk contribution
 theorem chunk_append (n m s a b acc:Nat) :
    chunk n m s (a+b) acc = chunk n m (s+a) b (chunk n m s a acc) :=
  (chunk_as_fold n m s (a+b) acc).trans
   ((foldRangeAppend (volumeStep n m) s a b acc).trans
    ((congrArg (fun x=> (List.range' (s+a) b).foldl (volumeStep n m) x)
      (chunk_as_fold n m s a acc).symm).trans
      (chunk_as_fold n m (s+a) b (chunk n m s a acc)).symm))
 theorem contribution_as_chunk (n m:Nat) : contribution n m=chunk n m 0 288 0 :=
   (contribution_as_fold n m).trans
   ((foldRangeToRange' (volumeStep n m) 288 0).trans (chunk_as_fold n m 0 288 0).symm)
#print axioms contribution_as_chunk
end ChapterSixVolume
