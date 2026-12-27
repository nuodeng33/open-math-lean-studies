namespace ChapterSixVolume
 theorem foldRangeAppend {R:Type} (f:R→Nat→R) (s a b:Nat) (x:R) :
    (List.range' s (a+b)).foldl f x =
      (List.range' (s+a) b).foldl f ((List.range' s a).foldl f x) := by
  have h : List.range' s (a+b) = List.range' s a ++ List.range' (s+a) b :=
    (by simpa only [Nat.one_mul] using (List.range'_append (s:=s) (m:=a) (n:=b) (step:=1)).symm)
  exact (congrArg (fun l : List Nat => l.foldl f x) h).trans List.foldl_append
 theorem foldRangeToRange' {R:Type} (f:R→Nat→R) (N:Nat) (x:R) :
  (List.range N).foldl f x=(List.range' 0 N).foldl f x :=
  congrArg (fun l : List Nat=> l.foldl f x) List.range_eq_range'
theorem split24_abstract (f:Nat→Nat→Nat→Nat) (h:∀ s a b acc:Nat, f s (a+b) acc = f (s+a) b (f s a acc)) :
 f 0 288 0 = (f 264 24 (f 240 24 (f 216 24 (f 192 24 (f 168 24 (f 144 24 (f 120 24 (f 96 24 (f 72 24 (f 48 24 (f 24 24 (f 0 24 0)))))))))))) := ((h 0 264 24 0).trans (congrArg (f 264 24) ((h 0 240 24 0).trans (congrArg (f 240 24) ((h 0 216 24 0).trans (congrArg (f 216 24) ((h 0 192 24 0).trans (congrArg (f 192 24) ((h 0 168 24 0).trans (congrArg (f 168 24) ((h 0 144 24 0).trans (congrArg (f 144 24) ((h 0 120 24 0).trans (congrArg (f 120 24) ((h 0 96 24 0).trans (congrArg (f 96 24) ((h 0 72 24 0).trans (congrArg (f 72 24) ((h 0 48 24 0).trans (congrArg (f 48 24) (h 0 24 24 0)))))))))))))))))))))
#print axioms split24_abstract
end ChapterSixVolume
