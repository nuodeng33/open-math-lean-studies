import MAISO4Trim

/-! # Existence of minimizers and a least attaining cap
The feasibility relation is closed even on the strata with zero columns.
The same compact parameter box works for all caps in [0,1]. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



abbrev Params (n m : ℕ) := (Fin n → X m) × X m

def box (S : ℝ) (n m : ℕ) : Set (Params n m) :=
  Icc ((fun _ _ => -K S),fun _ => -((m:ℝ)*K S))
      ((fun _ _ => K S),fun _ => 1+(m:ℝ)*K S)

def objective (S : ℝ) (p : Params n m) : ℝ := tiedRisk S (n := n) p.1 p.2

theorem compact_reduction (hS : 0 ≤ S) (hu : S < 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (W : Net n m) (b : X m) (hcap : gramCap W c) :
    ∃ p ∈ box S n m, gramCap (n := n) (m := m) p.1 c ∧
      objective S p ≤ tiedRisk S W b := by
  obtain ⟨U,a,hU,he,hJ⟩ := reduce_weights hS hu hc W b hcap Finset.univ
  have hdiag := fun i => hJ i (Finset.mem_univ _)
  refine ⟨(U,clipBias (m*K S) ∘ a),?_,hU,(clip_cost hS hu hc' hU hdiag a).trans he⟩
  have hp : 0 ≤ (m:ℝ)*K S := mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (K_large hS hu))
  exact ⟨⟨fun r i => (abs_le.mp (weight_abs hS hu hdiag r i)).1,fun _ => le_max_left _ _⟩,
    ⟨fun r i => (abs_le.mp (weight_abs hS hu hdiag r i)).2,
      fun i => max_le (by dsimp; linarith) (min_le_left _ _)⟩⟩

theorem objective_continuous (n m : ℕ) (hS : 0 ≤ S) (hu : S ≤ 1) :
    Continuous (objective S : Params n m → ℝ) := by
  letI := inputLaw_probability m hS hu
  unfold objective tiedRisk
  refine continuous_finset_sum _ fun i _ => ?_
  let f : Params n m → X m → ℝ := fun p x =>
    (x i - relu (p.2 i + ∑ j, (Matrix.transpose p.1 * Matrix.of p.1) i j * x j))^2
  have hf : Continuous f.uncurry := by
    simp only [f, relu, Matrix.mul_apply, Matrix.transpose_apply,Matrix.of_apply]
    fun_prop
  have he := continuous_parametric_integral_of_continuous (μ := inputLaw m S)
    hf (show IsCompact (Icc (0 : X m) 1) from isCompact_Icc)
  rw [Measure.restrict_eq_self_of_ae_mem (inputLaw_ae_unit m hS hu)] at he
  exact he

theorem cap_closed {T : Type} [TopologicalSpace T]
    {g : T → Fin n → X m} {d : T → ℝ} (hg : Continuous g) (hd : Continuous d) :
    IsClosed {p : T | gramCap (n := n) (m := m) (g p) (d p)} := by
  have hcon (i j : Fin m) :
      Continuous (fun p => (Matrix.transpose (g p) * Matrix.of (g p)) i j) := by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply]
    fun_prop
  simp only [gramCap, setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_le (hcon i j).abs ((hd.mul (hcon i i).sqrt).mul (hcon j j).sqrt)

theorem attain_box (n m : ℕ) (hS : 0 ≤ S) (hu : S < 1) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ∃ p ∈ box S n m, gramCap (n := n) (m := m) p.1 c ∧ objective S p = frontier m n S c := by
  let T := {p : Params n m | gramCap (n := n) (m := m) p.1 c}
  have hT : IsClosed T := cap_closed continuous_fst continuous_const
  have hzero : gramCap (0 : Net n m) c := fun i j _ => by simp
  obtain ⟨p,hp,hg,_⟩ := compact_reduction hS hu hc hc' (0 : Net n m) 0 hzero
  have hbox : IsCompact (box S n m) := isCompact_Icc
  obtain ⟨q,hq,hl⟩ := (hbox.inter_right hT).exists_isMinOn ⟨p,hp,hg⟩ (objective_continuous n m hS hu.le).continuousOn
  refine ⟨q,hq.1,hq.2,le_antisymm ?_ (cap_lower hq.2 q.2)⟩
  refine le_csInf ⟨_,(0 : Net n m),0,hzero,rfl⟩ ?_
  rintro _ ⟨W,b,hW,rfl⟩
  obtain ⟨u,hu',hg',he⟩ := compact_reduction hS hu hc hc' W b hW
  exact (hl ⟨hu',hg'⟩).trans he

theorem attainment (n m : ℕ) (hS : 0 ≤ S) (hu : S < 1) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    ∃ W : Net n m, ∃ b : X m, optimum S c W b := by
  obtain ⟨p,_,h,e⟩ := attain_box n m hS hu hc hc'
  exact ⟨p.1,p.2,h,e⟩

def meeting (m n : ℕ) (S : ℝ) : Set ℝ :=
  {d | d ∈ Icc (0 : ℝ) 1 ∧ frontier m n S d = frontier m n S 1}

theorem critical_exists (hm : n ≤ m) (hS : 0 ≤ S) (hu : S < 1) :
    ∃ d : ℝ, IsLeast (meeting m n S) d := by
  let A := {p : ℝ × Params n m | gramCap (n := n) (m := m) p.2.1 p.1}
  let B := {p : ℝ × Params n m | objective S p.2 = frontier m n S 1}
  let T := (Icc (0:ℝ) 1 ×ˢ box S n m) ∩ A ∩ B
  have hA : IsClosed A := cap_closed (continuous_fst.comp continuous_snd) continuous_fst
  have hB : IsClosed B := isClosed_eq ((objective_continuous n m hS hu.le).comp continuous_snd)
    continuous_const
  have hbox : IsCompact (box S n m) := isCompact_Icc
  have hT : IsCompact T := ((isCompact_Icc.prod hbox).inter_right hA).inter_right hB
  obtain ⟨p,hp,hc,he⟩ := attain_box n m hS hu zero_le_one le_rfl
  have hne : T.Nonempty := ⟨(1,p),⟨⟨⟨zero_le_one,le_rfl⟩,hp⟩,hc⟩,he⟩
  obtain ⟨q,hq,hl⟩ := hT.exists_isMinOn hne continuous_fst.continuousOn
  have hmem : q.1 ∈ Icc (0:ℝ) 1 := hq.1.1.1
  refine ⟨q.1,⟨hmem,le_antisymm ?_ (frontier_antitone hm hS hu.le hmem.1 hmem.2)⟩,?_⟩
  · exact (cap_lower hq.1.2 q.2.2).trans_eq hq.2
  · rintro t ⟨ht,het⟩
    obtain ⟨u,hU,hg,eh⟩ := attain_box n m hS hu ht.1 ht.2
    exact hl (show (t,u) ∈ T from ⟨⟨⟨ht,hU⟩,hg⟩,eh.trans het⟩)

theorem theorem1 (hn : 2 ≤ n) (hm : n < m) (hS : 0 ≤ S) (hu : S < 1) :
    (∀ d : ℝ, 0 ≤ d → d < 1/(n:ℝ) →
      frontier m n S d = ((m - n : ℕ) : ℝ) * variance S) ∧
    frontier m n S (1 / (n:ℝ)) < ((m - n : ℕ) : ℝ) * variance S ∧
    ∃ d : ℝ, IsLeast (meeting m n S) d ∧ 1/(n:ℝ) ≤ d := by
  obtain ⟨d,hd⟩ := critical_exists hm.le hS hu
  exact ⟨fun _ => frontier_eq_below_first_cap (by omega) hm.le hS hu.le,
    frontier_lt_at_first_cap hn hm hS hu, d,hd,
    first_cap_le_of_eq_unrestricted hn hm hS hu hd.1.1.1 hd.1.2⟩

#print axioms attainment
#print axioms theorem1

end
end MAIS.O4.Rank
