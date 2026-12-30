import KSFinalSides

namespace KSFinal
noncomputable section
open Forms
variable {K N I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype N] [DecidableEq N]

namespace Family
variable (F : Family K I (Square K N))


variable (J : Adjoint K (Square K N)) (G : Energy K (Square K N))

structure Adapted : Prop where
  left : ∀ i x y, G.B (F.E i*x) (F.E i*y) = |F.ν i| * G.B x y
  right : ∀ i x y, G.B (x*F.E i) (y*F.E i) = |F.ν i| * G.B x y
  adj : ∀ x y, G.B (J.ρ x) (J.ρ y) = G.B x y

theorem adapted_exists [Fintype I] (hf : ∀ i, J.ρ (F.E i) = F.E i) :
    ∃ G : Energy K (Square K N), F.Adapted J G := by
  obtain ⟨H,hH⟩ := F.left_right_exists
  have h1 := zero_lt_one (α:=K)
  let A := H.balance J.ρ 1 h1
  have hl (i) (x y : Square K N) : H.B (F.E i*x) (F.E i*y) = |F.ν i| * H.B x y :=
    hH (.inl i) x y
  have hr (i) (x y : Square K N) : H.B (x*F.E i) (y*F.E i) = |F.ν i| * H.B x y :=
    hH (.inr i) x y
  refine ⟨A,?_,?_,?_⟩
  · intro i x y
    unfold A
    rw [Energy.balance_val,Energy.balance_val,J.reverse,J.reverse,hf,hl,hr]
    ring
  · intro i x y
    unfold A
    rw [Energy.balance_val,Energy.balance_val,J.reverse,J.reverse,hf,hl,hr]
    ring
  · intro x y
    unfold A
    rw [Energy.balance_val,Energy.balance_val,J.involutive,J.involutive,div_one,div_one,add_comm]

variable {F J G} (h : F.Adapted J G)
include h

theorem Adapted.invariant (i : I) (x y : Square K N) :
    G.B (F.τ i x) (F.τ i y) = G.B x y := by
  apply mul_left_cancel₀ (abs_ne_zero.mpr (F.nz i))
  rw [← h.right i,F.shift,F.shift,h.left]

theorem Adapted.word_similar (l : List I) :
    ∃ c : K, 0 < c ∧ G.similar (LinearMap.mulLeft K (F.letters l).val) c := by
  induction l with
  | nil =>
    refine ⟨1,zero_lt_one,?_⟩
    intro x y
    simp [letters_nil]
  | cons i l ih =>
    obtain ⟨c,hc,hc'⟩ := ih
    refine ⟨|F.ν i| * c,mul_pos (abs_pos.mpr (F.nz i)) hc,?_⟩
    intro x y
    change G.B ((F.letters (i::l)).val*x) ((F.letters (i::l)).val*y) = _
    have ht : G.B ((F.letters l).val*x) ((F.letters l).val*y) = c*G.B x y := hc' x y
    rw [letters_cons,mul_assoc,mul_assoc,h.left,ht,mul_assoc]

theorem Adapted.mask [Invertible (2:K)] (x y : Square K N) (hx : J.ρ x=x) :
    G.B x (J.mask y) = G.B x y := by
  have ha := h.adj x y
  rw [hx] at ha
  rw [Adjoint.mask_val,map_smul,smul_eq_mul,map_add,ha,← two_mul,← mul_assoc,
    invOf_mul_self,one_mul]

end Family

end
end KSFinal
