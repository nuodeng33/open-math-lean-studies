import PuMeridian

noncomputable section
namespace Punctured

variable {n : ℕ} {C D : Page} (e : Edge n C D)

theorem Edge.reduce {S : Set C.H} (one : S ⊆ C.grade 1) {z : D.H}
    (hz : z ∈ spans D n (e.here S)) :
    ∃ a ∈ spans C n S, ∃ b ∈ C.grade (n+1), z = e.f a + e.pole * e.f b := by
  unfold spans at hz
  induction hz using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨w,hw,y,hy,rfl⟩ := h
    obtain ⟨x,hx,v,hv,rfl⟩ := e.middle hy
    rcases hw with rfl | ⟨w,hw,rfl⟩
    · refine ⟨0,zero_mem _,x,hx,?_⟩
      rw [mul_add,← mul_assoc,e.square,zero_mul,add_zero,map_zero,zero_add]
    · have md : w*v ∈ C.grade (n+1) := by
        rw [Nat.add_comm]
        exact C.cup (one hw) hv
      refine ⟨w*x,hits hw hx,-(w*v),neg_mem md,?_⟩
      rw [mul_add,← mul_assoc (e.f w) e.pole,e.anti (one hw),neg_mul,
          mul_assoc,map_mul,map_neg,map_mul,mul_neg]
  | zero => exact ⟨0,zero_mem _,0,zero_mem _,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨v,hv,w,hw,rfl⟩ := k
    exact ⟨a+v,add_mem ha hv,b+w,add_mem hb hw,by rw [map_add,map_add,mul_add]; abel⟩
  | neg _ _ h =>
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    exact ⟨-a,neg_mem ha,-b,neg_mem hb,by rw [map_neg,map_neg,mul_neg]; abel⟩

theorem Edge.erase {S : Set C.H} (one : S ⊆ C.grade 1) {v : C.H} (hv : v ∈ C.grade (n+2))
    (h : e.f v ∈ spans D n (e.here S)) : v ∈ spans C n S := by
  obtain ⟨a,ha,b,hb,eq⟩ := e.reduce one h
  have w : e.f (a - v) + e.pole * e.f b = 0 := by
    rw [map_sub,eq]
    abel
  have av := (e.separate (sub_mem (spans_grade one ha) hv) hb w).1
  rw [← sub_eq_zero.mp av]
  exact ha

end Punctured
