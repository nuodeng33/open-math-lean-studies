import RoutesModel

namespace Routes

theorem twenty_five :
    book example4 4 2 2 1 488281250 488281250 ∧
    book example4 4 2 2 2 19532500 24414062500 ∧
    ∀ l c v, book example4 4 2 2 l c v →
      19532500 ≤ c ∧ 488281250 ≤ v ∧ (c = 19532500 → l = 2) ∧ (v = 488281250 → l = 1) := by
  have h := conflict (e:=2) (j:=2) (a:=4) example4
    (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1,h.2.1,h.2.2.2.2⟩

theorem hundred_twenty_five :
    (∃ c v, book example4 4 2 3 2 c v) ∧
    ∀ l c v, book example4 4 2 3 l c v → 2 ≤ l := by
  obtain ⟨_,_,r⟩ := schedule (a:=4) (j:=2) example4 (by decide) rfl
  obtain ⟨y,_,g,t⟩ := r 3 (by decide) (by decide)
  refine ⟨⟨_,_,y,t,g⟩,?_⟩
  rintro l c v ⟨x,w,k⟩
  exact forced (by decide) (by decide) (by decide) (by decide) w k

end Routes
