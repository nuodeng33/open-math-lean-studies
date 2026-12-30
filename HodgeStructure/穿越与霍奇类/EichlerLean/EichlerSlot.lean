import EichlerSeparate

/-! Exact lift on a whole slot: the same transvection that removes the
lattice mismatch matches the marked classes and their common complement. -/

namespace EichlerPlane
noncomputable section

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {B : M →ₗ[R] M →ₗ[R] R} {Q : M → R}

def extend (T : M ≃ₗ[R] M) : Space R M ≃ₗ[R] Space R M where
  toFun x := (T x.1,x.2)
  invFun x := (T.symm x.1,x.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by simp
  map_smul' r x := by simp

def lift (h : Polar Q B) (T : M ≃ₗ[R] M) (w : M) : Space R M ≃ₗ[R] Space R M :=
  (extend T).trans (iso h w)

theorem lift_form (h : Polar Q B) {T : M ≃ₗ[R] M} (ht : ∀ x, Q (T x) = Q x)
    (w : M) (x : Space R M) : form Q (lift h T w x) = form Q x := by
  change form Q (iso h w (extend T x)) = _
  rw [isometry]
  change Q (T x.1) + x.2.1*x.2.2 = _
  rw [ht]
  rfl

theorem lift_fiber (h : Polar Q B) (T : M ≃ₗ[R] M) (w : M) :
    lift h T w (0,1,0) = (0,1,0) := by
  change shift B w (Q w) (T 0,1,0) = _
  simp [shift]

theorem lift_mark [IsDomain R] (h : Polar Q B) {T : M ≃ₗ[R] M}
    (ht : ∀ x, Q (T x) = Q x) {w d e : M} {a b n : R}
    (hn : n ≠ 0) (eq : e = T d + n • w)
    (norm : form Q (d,a,n) = form Q (e,b,n)) :
    lift h T w (d,a,n) = (e,b,n) := by
  have he := (lift_form h ht w (d,a,n)).trans norm
  change form Q (shift B w (Q w) (T d,a,n)) = _ at he
  change shift B w (Q w) (T d,a,n) = _
  simp only [shift,form,←eq,add_right_inj,mul_left_inj' hn] at he ⊢
  rw [he]

theorem lift_complement (h : Polar Q B) {T : M ≃ₗ[R] M}
    (ht : ∀ x y, B (T x) (T y) = B x y) {w d e x : M} {a n : R}
    (eq : e = T d + n • w) (ortho : a*n + B x d = 0) :
    ∃ a', lift h T w (x,a,0) = (T x,a',0) ∧ a'*n + B (T x) e = 0 := by
  refine ⟨a-B (T x) w,?_,?_⟩
  · change shift B w (Q w) (T x,a,0) = _
    simp [shift]
  · rw [eq,map_add,map_smul,ht,smul_eq_mul]
    calc
      _ = a*n + B x d := by ring
      _ = 0 := ortho

theorem slot [IsDomain R] (h : Polar Q B) {T : M ≃ₗ[R] M}
    (ht : ∀ x, Q (T x) = Q x)
    (hb : ∀ x y, B (T x) (T y) = B x y) {w d e : M} {a b n : R}
    (hn : n ≠ 0) (eq : e = T d + n • w)
    (norm : form Q (d,a,n) = form Q (e,b,n)) :
    ∃ S : Space R M ≃ₗ[R] Space R M, (∀ x, form Q (S x) = form Q x) ∧
      S (0,1,0) = (0,1,0) ∧ S (d,a,n) = (e,b,n) ∧
      ∀ x t, t*n + B x d = 0 →
        ∃ t', S (x,t,0) = (T x,t',0) ∧ t'*n + B (T x) e = 0 :=
  ⟨lift h T w,lift_form h ht w,lift_fiber h T w,
    lift_mark h ht hn eq norm,fun _ _ => lift_complement h hb eq⟩

end
end EichlerPlane
