module

public import StructureCompetition.PencilSelection.OneRule

/-!
# Independence of the low coordinates modulo the prefix

PENCIL-SELECTION.md §2. A vector of degree at most six in the old
space has no coefficients at 6, 5, or 3. Use these rows in order.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

theorem drop_last {S : Reg} {f g : ℝ[X]} {m n : ℕ}
    (hb : bounded S m) (hn : m < n) (hm : f.Monic) (hd : f.natDegree = n)
    (hg : g ∈ augment S f) (hl : g.natDegree < n) : g ∈ S := by
  obtain ⟨y,hy,a,rfl⟩ := mem_augment.mp hg
  have he := coeff_eq_zero_of_natDegree_lt hl
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt ((hb y hy).trans_lt hn),
    smul_eq_C_mul,coeff_C_mul,← hd,hm.coeff_natDegree,mul_one,zero_add] at he
  simpa only [he,zero_smul,add_zero] using hy

lemma early_cubic {p : ℝ[X]} (hp : p ∈ early) : p.coeff 3 = 0 := by
  obtain ⟨u,hu,a,rfl⟩ := mem_augment.mp hp
  have hd : u.natDegree < 3 := (program_degree program_first _ hu).trans_lt (by decide)
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt hd,smul_eq_C_mul,coeff_C_mul,coeff_X_pow]
  norm_num

variable {P : Prefix}

theorem small_old {p : ℝ[X]} (h : p ∈ P.D) (hp : p ∈ P.V) : p ∈ early := by
  have h₁ := drop_last (bounded_U P) (by decide : 8 < 12) (monic_T P) (degree_T P) hp
    ((low_bounded P p h).trans_lt (by decide))
  exact drop_last (program_degree program_early) (by decide : 2^2 < 8)
    (monic_H P) (degree_H P) h₁ ((low_bounded P p h).trans_lt (by decide))

theorem low_zero {x y z : ℝ} (h : P.low x y z ∈ P.V) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have he := small_old (low_mem P x y z) h
  have h₆ := coeff_eq_zero_of_natDegree_lt
    ((program_degree program_early _ he).trans_lt (by decide : 2^2 < 6))
  have h₅ := coeff_eq_zero_of_natDegree_lt
    ((program_degree program_early _ he).trans_lt (by decide : 2^2 < 5))
  have h₃ := early_cubic he
  norm_num [Prefix.low,Prefix.L,quartic,coeff_add,coeff_C_mul,coeff_mul_X_pow',
    coeff_mul_X,coeff_X_pow,coeff_X] at h₆ h₅ h₃
  exact ⟨h₆,h₅,by simpa [h₆,h₅] using h₃⟩

theorem correct_zero {l : Pair} {w : ℝ} (h : correct P l w ∈ P.V) : l = 0 ∧ w = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := low_zero h
  have hw : w = 0 := by linarith
  rw [hw,mul_zero,add_zero] at h₁ h₂
  exact ⟨Prod.ext (by change l.1=0; linarith) (by change l.2=0; linarith),hw⟩

theorem correct_add (P : Prefix) (l k : Pair) (v w : ℝ) :
    correct P (l+k) (v+w) = correct P l v + correct P k w := by
  simp only [correct,Prod.fst_add,Prod.snd_add]
  rw [show -(l.1+k.1+P.displacement.1*(v+w))/2 =
      -(l.1+P.displacement.1*v)/2 + -(k.1+P.displacement.1*w)/2 by ring,
    show -(l.2+k.2+P.displacement.2*(v+w))/2 =
      -(l.2+P.displacement.2*v)/2 + -(k.2+P.displacement.2*w)/2 by ring,
    show -(v+w)/2 = -v/2 + -w/2 by ring]
  simp only [Prefix.low,map_add]
  ring

end
end StructureCompetition.PencilSelection
