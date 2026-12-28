module

public import StructureCompetition.SignedGluing.Separation

/-!
# Comparing arbitrary six-product programs with two shared marks

SIGNED-GLUING.md (4). Each test has its own octic. Only the
weak factorization and the prefix are required to be consistent.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def tests (F G D E : ℝ[X]) (s t : ℝ) : Bool → TrialSpace :=
  fun i => if i then packed (F+C t*G) E else packed (F+C s*G) D

variable {F G D E : ℝ[X]} {s t : ℝ} {P : Prefix}

theorem test_at (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (hh : P.h ≠ 0) (hd : D-P.H ∈ early) (s : ℝ) : TestPoint P (packed (F+C s*G) D) := by
  have hm := shifted_leading hs.first hs.deg1 hs.deg2 P.V.zero_mem s
  rw [add_zero] at hm
  exact ⟨hh,_,_,⟨(P.V*P.V).add_mem hf (mul_C_mem _ hg),hm.1,hm.2,hd⟩,rfl⟩

theorem tests_weak (hs : StandardPair F G) (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V)
    (hh : P.h ≠ 0) (hd : D-P.H ∈ early) (he : E-P.H ∈ early) (s t : ℝ) :
    ∀ i, TestPoint P (tests F G D E s t i) := by
  rintro (_|_)
  · exact test_at hs hf hg hh hd s
  exact test_at hs hf hg hh he t

theorem recovered_over (hn : s ≠ t) {y : Bool → TrialSpace} (hy : ∀ i, overPrefix P (y i)) :
    ∃ p q, MarkValue P p ∧ MarkValue P q ∧
      dist (packed F G) (packed (recoverF s t p q) (recoverG s t p q)) ≤
        separationFactor s t * dist (tests F G D E s t) y := by
  obtain ⟨p,_,hp,_,he⟩ := hy false
  obtain ⟨q,_,hq,_,hf⟩ := hy true
  have h₁ := dist_le_pi_dist (tests F G D E s t) y false
  have h₂ := dist_le_pi_dist (tests F G D E s t) y true
  rw [he,Prod.dist_eq] at h₁
  rw [hf,Prod.dist_eq] at h₂
  exact ⟨p,q,hp,hq,recovered_dist hn (max_le_iff.mp h₁).1 (max_le_iff.mp h₂).1⟩

theorem joint_common (hn : s ≠ t) (F G D E : ℝ[X])
    {R : Prefix → Prop} (hR : ∀ Q : Prefix, Q.h ≠ 0 → R Q) :
    rho24 F G ≤ separationFactor s t * commonCost R (tests F G D E s t) := by
  have ht := zero_lt_one.trans_le (separation_one s t)
  rw [mul_comm,← div_le_iff₀ ht]
  apply (Metric.le_infDist (common_nonempty hR Bool)).mpr
  rintro y ⟨P,_,hy⟩
  obtain ⟨p,q,hp,hq,hd⟩ := recovered_over (F:=F) (G:=G) (D:=D) (E:=E) hn hy
  rw [div_le_iff₀ ht,mul_comm]
  exact ((recover_joint hn hp hq).bounds F G).trans hd

end
end StructureCompetition.SignedGluing
