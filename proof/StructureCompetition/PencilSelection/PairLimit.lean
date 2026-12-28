module

public import StructureCompetition.PencilSelection.PairDistance

/-!
# Zero joint distance and coefficientwise approximation by actual pairs

PAIR-OBSTRUCTION.md §1. A fixed invertible change of the two
outputs can be made before taking a limit without leaving the
capped simultaneous family.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def JointLimit (f g : ℝ[X]) : Prop :=
  ∃ p q : ℕ → ℝ[X], CoeffLimit p f ∧ CoeffLimit q g ∧ ∀ᶠ n in atTop, Joint24 (p n) (q n)

variable {f g p q : ℝ[X]} {s t : ℕ → ℝ[X]}

theorem CoeffLimit.pack (h : CoeffLimit s p) :
    Tendsto (fun n => coefficients (s n)) atTop (𝓝 (coefficients p)) := by
  have he : Tendsto (fun n => fun i : Fin 65 => (s n).coeff i.val) atTop
      (𝓝 (fun i : Fin 65 => p.coeff i.val)) := tendsto_pi_nhds.mpr fun i => h i.val
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 65 => ℝ)).continuousAt.tendsto.comp he)

theorem unpack_joint (h : Tendsto (fun n => coefficients (s n)) atTop (𝓝 (coefficients p)))
    (hp : p.natDegree ≤ 24) (hs : ∀ n, (s n).natDegree ≤ 24) : CoeffLimit s p := by
  intro j
  by_cases hj : j < 65
  · exact ((PiLp.continuous_apply 2 (fun _ : Fin 65 => ℝ) ⟨j,hj⟩).continuousAt.tendsto.comp h)
  have he : 24 < j := by omega
  simp only [coeff_eq_zero_of_natDegree_lt (hp.trans_lt he),
    fun n => coeff_eq_zero_of_natDegree_lt ((hs n).trans_lt he)]
  exact tendsto_const_nhds

theorem JointLimit.zero (h : JointLimit f g) : rho24 f g = 0 := by
  obtain ⟨p,q,hp,hq,he⟩ := h
  apply (Metric.mem_closure_iff_infDist_zero joint_nonempty).mp
  exact mem_closure_of_tendsto (hp.pack.prodMk_nhds hq.pack)
    (he.mono fun n hn => ⟨p n,q n,hn,rfl⟩)

theorem rho24_zero_iff (hf : f.natDegree ≤ 24) (hg : g.natDegree ≤ 24) :
    rho24 f g = 0 ↔ JointLimit f g := by
  refine ⟨fun h => ?_,JointLimit.zero⟩
  obtain ⟨x,hx,ht⟩ := mem_closure_iff_seq_limit.mp
    ((Metric.mem_closure_iff_infDist_zero joint_nonempty).mpr h)
  choose p q hp hq using hx
  rw [funext hq] at ht
  exact ⟨p,q,unpack_joint ht.fst_nhds hf (fun n => (hp n).1),
    unpack_joint ht.snd_nhds hg (fun n => (hp n).2.1),Eventually.of_forall hp⟩

def mixPair (a b : ℝ) (p q : ℝ[X]) := C a*p+C b*q

theorem mix_degree (hp : p.natDegree ≤ 24) (hq : q.natDegree ≤ 24) (a b : ℝ) :
    (mixPair a b p q).natDegree ≤ 24 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hp)
    ((natDegree_C_mul_le _ _).trans hq))

theorem Joint24.mix (h : Joint24 p q) (a b c d : ℝ) :
    Joint24 (mixPair a b p q) (mixPair c d p q) := by
  obtain ⟨hp,hq,V,hV,hp',hq'⟩ := h
  have hm (x y : ℝ) : mixPair x y p q ∈ V := V.add_mem (mul_C_mem _ hp') (mul_C_mem _ hq')
  exact ⟨mix_degree hp hq _ _,mix_degree hp hq _ _,V,hV,hm _ _,hm _ _⟩

theorem CoeffLimit.mix (hp : CoeffLimit s p) (hq : CoeffLimit t q) (a b : ℝ) :
    CoeffLimit (fun n => mixPair a b (s n) (t n)) (mixPair a b p q) :=
  (hp.C_mul tendsto_const_nhds).add (hq.C_mul tendsto_const_nhds)

theorem JointLimit.mix (h : JointLimit p q) (a b c d : ℝ) :
    JointLimit (mixPair a b p q) (mixPair c d p q) := by
  obtain ⟨s,t,hp,hq,he⟩ := h
  exact ⟨_,_,hp.mix hq _ _,hp.mix hq _ _,he.mono fun _ hn => hn.mix _ _ _ _⟩

end
end StructureCompetition.PencilSelection
