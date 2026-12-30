import CrossRayAngle

namespace CrossRay

theorem four (a : Kind) :
    (basis a).map (hol a) = [2,1,1,0] ∧
    (∀ t ∈ setOfFour a, action a t) ∧
    (∀ t ∈ setOfFour a,
       (t.e = 1 → hol a t.x = 0 ∨ hol a t.y = 0) ∧
       (t.e = index a - 1 → hol a t.x = 2 ∨ hol a t.y = 2)) := by
  exact ⟨(hodge a).1,fun _ h => (selected a h).2,no_top a⟩

theorem active (a : Kind) (m : ℕ) (hm : 0 < m) :
    (∀ k ∈ basis a, action a (scale a k (head a))) ∧
    (∀ r ∈ turns a, tangent a r = r) ∧
    (¬ ∃ js, Regular m (branch a) js ∧ js.sum ≤ m*coverDegree a) := by
  have u := output a m hm
  refine ⟨?_,u.2⟩
  intro k h
  rw [← primitive] at h
  obtain ⟨l,p⟩ := List.mem_filter.mp h
  exact u.1 k (List.mem_range.mp l) (by simpa using p)

end CrossRay
