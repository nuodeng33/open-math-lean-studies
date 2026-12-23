module

public import StructureCompetition.SignedGluing.InvariantGap

/-!
# Turning the invariant gap into a linear loss in |b−a|r

SIGNED-GLUING.md §3. The product error pays an additional factor
r because both observable factors are small. No positive lower bound
on |b−a| is used.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {r a b d : ℝ}

theorem factor_loss {p q : ℝ × ℝ} (hp : ‖p‖ ≤ 6*r)
    (hq : dist q p ≤ d) (hd : d ≤ r) :
    |invariant q-invariant p| ≤ 13*r*d := by
  have hn := dist_nonneg.trans hq
  have hr := hn.trans hd
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hp
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff] at hq
  have h₁ : |q.1| ≤ 7*r := by
    have hu := abs_sub_abs_le_abs_sub q.1 p.1
    linarith only [hu,hp.1,hq.1,hd]
  rw [invariant,invariant,
    show q.1*q.2-p.1*p.2=q.1*(q.2-p.2)+(q.1-p.1)*p.2 by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₁ hq.2 (abs_nonneg _) (by positivity))
    (mul_le_mul hq.1 hp.2 (abs_nonneg _) hn)).trans_eq (by ring)

theorem Small.mismatch (h : Small r a b) (hm : Matched (signedPanel r a b) d) :
    |b-a| * r ≤ 26*d := by
  obtain ⟨p,q,he,hp,hq⟩ := hm
  rcases le_total d r with hd|hd
  · have hv := h.separation
    obtain ⟨hl,hr⟩ := endpoint_values r a b
    rw [hl] at hp hv
    rw [hr] at hq hv
    have h₁ := factor_loss (h.factor_bound h.left) hp hd
    have h₂ := factor_loss (h.factor_bound h.right) hq hd
    rw [he] at h₁
    rw [abs_sub_comm] at h₂
    have hu := hv.trans ((abs_sub_le _ (invariant q) _).trans (add_le_add h₂ h₁))
    apply le_of_mul_le_mul_right _ h.pos
    linarith only [hu]
  have ht := (abs_sub b a).trans (add_le_add h.right h.left)
  linarith only [mul_le_mul_of_nonneg_right ht h.pos.le,hd,h.pos]

end
end StructureCompetition.SignedGluing
