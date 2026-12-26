module

public import TensorFrontiers.TR10.Cubic.Local.Row

/-! The outside row is either controlled by the target parameter or has one prescribed leading term. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local

variable {R : Type} [CommRing R] {ι κ : Type} [Fintype ι] [Fintype κ]
  {σ : Place R} {T : Cube ι} {p : κ → ι → ℂ} {c : κ → ℂ}

open scoped Matrix

omit [Fintype ι] in
theorem div_star (S : Finset κ) (w x y z : κ → R) (d : R)
    (ha : d ∣ form w x y z) (ho : ∀ t ∉ S, d ∣ w t * x t * y t * z t) :
    d ∣ starForm S (w * x) y z := by
  have he : starForm S (w * x) y z = form w x y z -
      ∑ t ∈ Sᶜ, w t * x t * y t * z t := by
    rw [form,← Finset.sum_add_sum_compl S,add_sub_cancel_right]
    rfl
  rw [he]
  exact dvd_sub ha (Finset.dvd_sum fun i hi => ho _ (Finset.mem_compl.mp hi))

variable [DecidableEq ι] [DecidableEq κ]
  {i : ι} {A : κ → ℂ} {s : Run σ T p c} {C : Chart p c i A}

omit [DecidableEq κ] in
theorem raw_at (s : Run σ T p c) (l : ι) : At s l (fun t => s.P t l) := by
  refine ⟨Pi.single l 1,?_,?_⟩
  · funext j
    by_cases hj : j = l <;> simp [hj]
  rw [mulVec_single_one]
  rfl

theorem Center.saturates (X : Center s C) (P : Matrix κ ι R)
    (hr : ∀ l ∈ C.B, At s l (fun t => P t l)) :
    Saturates σ P C.S C.B (s.w * X.f) := by
  intro u hu
  obtain ⟨a,ha⟩ := C.maximal u (by
    intro j hj
    have h := hu j hj
    simp only [starForm,Function.comp_apply,Pi.mul_apply,map_mul,s.redw,
      at_red X.row,at_red (hr j hj)] at h
    exact h)
  refine ⟨a,fun t ht => (ha t ht).trans ?_⟩
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.map_apply,show σ.res (P t j) = p t j from at_red (hr j hj) t]

theorem Center.divide (X : Center s C) {d : R} (hε : d ∣ s.ε)
    (hx : ∀ t ∉ C.S, d ∣ X.f t) {v w : ι → ℂ} {y z : κ → R}
    (hy : IsRow s v y) (hz : IsRow s w z) :
    d ∣ starForm C.S (s.w * X.f) y z := by
  refine div_star _ _ _ _ _ _ (hε.trans (X.row.dvd hy hz)) ?_
  intro t ht
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (hx t ht) _) _) _

variable [IsDomain R]

theorem Center.leading_term (X : Center s C) {r : R} {u : κ → R}
    (hr : r ≠ 0) (hε : ¬ s.ε ∣ r) (hu : ∀ t ∉ C.S, X.f t = r * u t) :
    ∃ b : ℂ, ∀ t ∉ C.S, σ.res (u t) = b * A t := by
  apply X.detect r hr u hu
  intro v w hv hw
  let y := s.P *ᵥ (σ.lift ∘ v)
  let z := s.P *ᵥ (σ.lift ∘ w)
  have hy : IsRow s v y := constant_row _ _
  have hz : IsRow s w z := constant_row _ _
  have hm := X.saturates s.P (fun j _ => raw_at s j)
  have he := (Tiny.of_not_dvd σ hε).dvd
  have hf : ∀ t ∉ C.S, r ∣ X.f t := fun t ht => ⟨_,hu t ht⟩
  have hs := star_tiny hm y z (fun t ht => (hy.red t).trans (hv _ ht))
    (fun t ht => (hz.red t).trans (hw _ ht)) r 1
    (fun i _ j _ => by rw [one_mul]; exact X.divide he hf (raw_at _ _) (raw_at _ _))
    (fun i _ => by rw [one_mul]; exact X.divide he hf (raw_at _ _) hy)
    (fun i _ => by rw [one_mul]; exact X.divide he hf (raw_at _ _) hz)
  rw [one_mul] at hs
  have hd := (Tiny.of_not_dvd σ hε)
  obtain ⟨ξ,hξ⟩ := X.row.dvd hy hz
  have hg : Tiny σ r (form s.w X.f y z) := by rw [hξ]; exact hd.mul ξ
  have heq : form s.w X.f y z - starForm C.S (s.w * X.f) y z =
      r * ∑ t ∈ C.Sᶜ, s.w t * u t * y t * z t := by
    rw [form,← Finset.sum_add_sum_compl C.S,starForm]
    simp only [Pi.mul_apply,add_sub_cancel_left,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [hu t (Finset.mem_compl.mp ht)]
    ring
  have ha := hg.sub hs
  rw [heq] at ha
  have hb := ha.cancel hr
  simpa only [map_sum,map_mul,hy.red,hz.red,s.redw] using hb

end TensorFrontiers.TR10.Cubic.Local
