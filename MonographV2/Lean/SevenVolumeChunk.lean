import SevenVolumeArithmetic
namespace ChapterSixVolume
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
def chunk (n m lo len acc:Nat) : Nat :=
  let rows:=slots.map (rowData n m)
  (List.range' lo len).foldl (fun acc k=>
    if extra n k then
      let (p,g):=rows.foldl (stepRow n k) (U,0)
      acc+g+(if m=24 then 48*p else 0)
    else acc) acc
theorem chunk_sample : chunk 1 1 0 24 0 = 195021097 := by decide +kernel
#print axioms chunk_sample
end ChapterSixVolume
