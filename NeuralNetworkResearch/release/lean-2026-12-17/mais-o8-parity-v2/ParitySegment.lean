import ParityRay

/-! Closed arc, strict probe, top and tied predicates in the actual model.
   No claim yet of uniqueness among candidate rays. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Finset Real
variable {η r s : ℝ}

def terminal (η s : ℝ) := ray (s / √η)
def qRay (s : ℝ) := Kval*s^2-1
def tRay (η s : ℝ) := s^2*size V/η

theorem V_size : size V = (255^2*12^2+12^2+5^2)/(12^2*827^2) := by
  norm_num [V,size]

theorem constants : 0 < Kval ∧ 0 < size V ∧ 2*size V/Kval < 47 ∧ 47 < 12/eps := by
  rw [V_size]
  norm_num [Kval,eps]

theorem ray_size (r : ℝ) : size (ray r) = r^2*size V := by
  simp only [ray,size,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem visible_ray (hr : 0 < r) : 0 < gate (ray r) (probe L) := by
  rw [input.2.2.2.2]
  simp only [gate,ray,V,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith

theorem top_ray (hr : 0 < r) {i : Site} (hc : c i = L) :
    0 < g (ray r) i ↔ 600 ≤ p i := by
  rw [ray_height,mul_pos_iff_of_pos_left (by positivity)]
  have he : 0 < (H i : ℝ) ↔ 0 < H i := Int.cast_pos
  rw [he,H,Length827Grid.height,hc]
  change 0 < 12*(p i:ℤ)-(3060+5*(827:ℤ)) ↔ 600 ≤ p i
  omega

theorem tied_ray (hr : 0 < r) (i : Site) :
    g (ray r) i = 0 ↔ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 68 ∧ c i = 12*j ∧ p i = 255+5*j := by
  rw [ray_height,mul_eq_zero,or_iff_right (by positivity : r/9924 ≠ 0),Int.cast_eq_zero,
      ←Length827Grid.tie_iff]
  obtain ⟨h1,h2,h3,h4,_⟩ := encoded i
  exact ⟨fun h => ⟨h2,h3,h1,h4.symm,h⟩,fun h => h.2.2.2.2⟩

theorem terminal_spec (he : 0 < η) (hs : 0 < s) :
    balanced (terminal η s) ∧ 0 < gate (terminal η s) (probe L) ∧
    limitQ η (terminal η s)-1 = qRay s ∧ size (terminal η s) = tRay η s ∧
    (qRay s ≤ 1 → tRay η s < 47/η) := by
  have h : 0 < s/√η := by positivity
  refine ⟨balanced_ray h.le,visible_ray h,?_,?_,?_⟩
  · rw [terminal,curvature_ray h.le,div_pow,sq_sqrt he.le,qRay]
    field_simp
  · rw [terminal,ray_size,div_pow,sq_sqrt he.le,tRay]
    ring
  · intro hx
    obtain ⟨hk,hv,h47,_⟩ := constants
    unfold tRay
    apply (div_lt_div_iff_of_pos_right he).mpr
    apply lt_of_le_of_lt _ h47
    rw [le_div_iff₀ hk]
    unfold qRay at hx
    linarith [mul_le_mul_of_nonneg_right hx hv.le]

theorem terminal_arc (he : 0 < η) (hs : 0 < s) :
    arc η (terminal η s) ↔ 1/(256*(827:ℝ)^2) ≤ qRay s ∧ qRay s ≤ 1-3/(10*12*827) := by
  rw [arc,(terminal_spec he hs).2.2.1,L]
  norm_num

end MAIS.CoinLine.Parity.Original
