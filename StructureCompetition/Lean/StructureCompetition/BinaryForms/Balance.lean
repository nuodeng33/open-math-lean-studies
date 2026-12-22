module

public import StructureCompetition.BinaryForms.Represent

/-! The first-order condition for local maxima, with a concrete radial support and uniqueness in the nonconstant case. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d n N : ℕ} {P Q : ℝ[X]} {S T : Finset ℝ} {w v : ℝ → ℝ}

theorem trace_neg (d : ℕ) (P : ℝ[X]) (t : ℝ) : traceForm d (-P) t= -traceForm d P t := by
  simpa only [neg_one_smul,neg_one_mul] using trace_scale d P (-1) t

theorem Support.neg (h : Support d P S w) : Support d (-P) S w := by
  refine ⟨by rw [spectral_neg,h.unit],fun s hs => ⟨h.location s hs,?_⟩,h.pos,?_⟩
  · rw [Active,trace_neg,abs_neg]
    exact h.sign s hs
  conv_lhs => arg 1; rw [h.repr]
  simp only [mixture,trace_neg,mul_neg,neg_smul,Finset.sum_neg_distrib]

theorem radial_support (h : 2*n<N) :
    Support (2*n) (radial n) (mesh N) (fun _ => (moment n N)⁻¹) := by
  refine ⟨radial_spectral n,fun s hs => ⟨mesh_mem _ _ hs,?_⟩,
    fun _ _ => inv_pos.mpr (moment_positive h),?_⟩
  · rw [Active,radial_trace,abs_one]
  rw [mixture,mesh,Finset.sum_image (sample_monotone (Nat.zero_lt_of_lt h)).injective.injOn]
  simp only [radial_trace,mul_one,←Finset.smul_sum]
  change radial n=(moment n N)⁻¹ • sampleSum n N
  rw [sample_identity h,inv_smul_smul₀ (moment_positive h).ne']

theorem LocalMaximum.balanced (hm : LocalMaximum d P) : Balanced d P := by
  by_cases hn : Nonconstant d P
  · exact hm.balance_finite hn
  obtain ⟨k,rfl,he⟩ := constant_maximum hm hn
  have hh := radial_support (Nat.lt_succ_self (2*k))
  rcases he with rfl|rfl
  · exact ⟨_,_,hh⟩
  exact ⟨_,_,hh.neg⟩

theorem LocalMinimum.balanced (hm : LocalMinimum d P) :
    Balanced d ((spectral d P)⁻¹ • P) :=
  ((normalize_iff hm.1 hm.2.1).mp hm).balanced

theorem Support.read_weight (h : Support d P S w) {t : ℝ}
    (he : ∀ s∈S, traceForm d Q s=if s=t then traceForm d P s else 0) :
    pair d P Q=if t∈S then w t else 0 := by
  rw [h.pairing]
  by_cases ht : t∈S
  · rw [ite_eq_left ht,Finset.sum_eq_single_of_mem t ht,he t ht,ite_eq_left rfl,mul_assoc,
      ←sq,(h.sign t ht).square,mul_one]
    intro s hs ne
    rw [he s hs,ite_eq_right ne,mul_zero]
  rw [ite_eq_right ht]
  exact Finset.sum_eq_zero (fun s hs => by
    rw [he s hs,ite_eq_right (show s≠t from fun e => ht (e ▸ hs)),mul_zero])

theorem Support.unique (h : Support d P S w) (g : Support d P T v) (hn : Nonconstant d P) :
    S=T ∧ ∀ t∈S, w t=v t := by
  obtain ⟨hf,hd⟩ := contact_count h.form h.unit.le hn
  rw [Set.ncard_eq_toFinset_card _ hf] at hd
  obtain ⟨B,_,he⟩ := signed_cardinals (S := hf.toFinset) (P := P)
    (fun _ ht => hf.mem_toFinset.mp ht) (Nat.le_succ_of_le hd)
  have heq (t : ℝ) : (if t∈S then w t else 0)=(if t∈T then v t else 0) :=
    (h.read_weight (Q := B t) (fun s hs => he s (hf.mem_toFinset.mpr (h.active s hs)) t)).symm.trans
      (g.read_weight (fun s hs => he s (hf.mem_toFinset.mpr (g.active s hs)) t))
  have he' : S=T := by
    ext t
    have hh := heq t
    constructor
    · intro hs
      by_contra ht
      rw [ite_eq_right ht,ite_eq_left hs] at hh
      exact (h.pos t hs).ne' hh
    intro ht
    by_contra hs
    rw [ite_eq_right hs,ite_eq_left ht] at hh
    exact (g.pos t ht).ne hh
  subst T
  exact ⟨rfl,fun t ht => by simpa only [ite_eq_left ht] using heq t⟩

end
end StructureCompetition.BinaryForms
