import O92Velocity
import O92Motion

/-! # MAIS-O92: deterministic finite-time death of the only active gate
Invariant region proof via monotonicity of all inputs, the charge s − gⱼ,
and non-crossing at the nonsmooth gate. No fixed gate mask is assumed. -/
open Set Filter Topology MeasureTheory
namespace O92.Death
noncomputable section

variable {G : Type*} [Fintype G] [AddGroup G] {γ : ℝ → Param G}

def Good (p : Param G) :=
  Safe p ∧ 0 < s p ∧ s p < 1 ∧ ∀ j, j ≠ 0 → 2 < g j p

def Dies (γ : ℝ → Param G) :=
  ∃ t ∈ Icc 0 (time G), dead (γ t) ∧ ∀ u : ℝ, t ≤ u → γ u = γ t

private theorem input_mono (hf : Flow full γ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, Safe (γ t))
    (i : Fin 3) (hi : i ≠ 2) (j : G) : γ b (i,j) ≤ γ a (i,j) := by
  classical
  exact mono hf ha hab (co i j) (fun t ht _ hv => (every_input (h t ht) hv i hi j).1)

private theorem decrease (hf : Flow full γ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (h : ∀ t ∈ Ioo a b, Safe (γ t))
    (i j : G) : inp i j (γ b) ≤ inp i j (γ a) :=
  add_le_add (input_mono hf ha hab h 0 (by decide) i)
    (input_mono hf ha hab h 1 (by decide) j)

private theorem nonneg (hf : Flow full γ) (hi : Good (γ 0)) {b : ℝ}
    (hb : 0 ≤ b) (h : ∀ t ∈ Ioo 0 b, Safe (γ t)) : 0 ≤ s (γ b) := by
  apply no_cross hf hb s hi.2.1.le
  intro t ht hn v hv
  rw [inactive (h t ht) hv hn, map_zero]

theorem safe_all (hf : Flow full γ) (hi : Good (γ 0)) {T : ℝ} (hT : 0 ≤ T) :
    Safe (γ T) := by
  classical
  by_contra hbad
  have ho : IsOpen {p : Param G | Safe p} := isOpen_iff_mem_nhds.mpr fun _ hp => near_safe hp
  let U := Icc 0 T ∩ γ ⁻¹' {p | Safe p}ᶜ
  have hu : IsClosed U := (hf.1.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed
    isClosed_Icc ho.isClosed_compl
  have hk : IsCompact U := isCompact_Icc.of_isClosed_subset hu inter_subset_left
  obtain ⟨a,ha,hmin⟩ := hk.exists_isMinOn ⟨T,⟨hT,le_rfl⟩,hbad⟩ continuousOn_id
  have h : ∀ t ∈ Ioo 0 a, Safe (γ t) := by
    intro t ht
    by_contra hn
    exact ht.2.not_ge (hmin (show t ∈ U from ⟨⟨ht.1.le,ht.2.le.trans ha.1.2⟩,hn⟩))
  apply ha.2
  refine And.intro (fun i j hij => (decrease hf le_rfl ha.1.1 h i j).trans_lt
    (hi.1.1 i j hij)) ?_
  intro j hj
  have q : (s (G:=G) - g j) (γ a) ≤ (s (G:=G) - g j) (γ 0) := by
    apply mono hf le_rfl ha.1.1
    intro t ht v hv
    have hs : ∀ r ∈ Ioo 0 t, Safe (γ r) :=
      fun r hr => h r ⟨hr.1,hr.2.trans ht.2⟩
    have ht₀ := nonneg hf hi ht.1.le hs
    have ht₁ : s (γ t) ≤ 1 :=
      (decrease hf le_rfl ht.1.le hs 0 0).trans hi.2.2.1.le
    exact sub_nonpos.mpr (barrier (h t ht) hv ht₀ ht₁ j hj)
  simp only [ContinuousLinearMap.sub_apply] at q
  linarith [nonneg hf hi ha.1.1 h, hi.2.2.1, hi.2.2.2 j hj]

variable [Nontrivial G]
theorem reaches (hf : Flow full γ) (hi : Good (γ 0)) {T : ℝ} (hT : time G ≤ T) :
    s (γ T) = 0 := by
  classical
  have ht := (time_pos G).le.trans hT
  have h : ∀ t ∈ Ioo 0 T, Safe (γ t) := fun _ ht' => safe_all hf hi ht'.1.le
  refine le_antisymm (le_of_not_gt fun hpos => ?_) (nonneg hf hi ht h)
  have hb : s (γ T) - s (γ 0) ≤ (T - 0) * (-1/time G) := by
    apply bound hf le_rfl ht
    intro t ht' v hv
    have hh : ∀ r ∈ Ioo t T, Safe (γ r) := fun r hr => safe_all hf hi (ht'.1.trans hr.1).le
    have hst : s (γ T) ≤ s (γ t) := decrease hf ht'.1.le ht'.2.le hh 0 0
    exact descent (h t ht') hv (hpos.trans_le hst)
  have hq : (T - 0) * (-1/time G) ≤ -1 := by
    rw [sub_zero,← mul_div_assoc,div_le_iff₀ (time_pos G)]
    linarith
  linarith [hi.2.2.1]

theorem finite_death (hf : Flow full γ) (hi : Good (γ 0)) : Dies γ := by
  classical
  let b := time G
  have hb : 0 ≤ b := (time_pos G).le
  refine ⟨b,⟨hb,le_rfl⟩,?_,?_⟩
  · intro a c
    by_cases hac : (a,c) = ((0,0) : G × G)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hac
      exact (reaches hf hi le_rfl).le
    exact ((safe_all hf hi hb).1 a c hac).le
  intro u hu
  have hh : ∀ t ∈ Ioo b u, Safe (γ t) := fun _ ht => safe_all hf hi (hb.trans ht.1.le)
  have z0 := reaches hf hi hu
  have z1 := reaches hf hi (T:=b) le_rfl
  simp only [s,inp,ContinuousLinearMap.add_apply,co_apply] at z0 z1
  have h0 := input_mono hf hb hu hh 0 (by decide) 0
  have h1 := input_mono hf hb hu hh 1 (by decide) 0
  have hi' (i : Fin 3) (hi₂ : i ≠ 2) (j : G) (hj : j ≠ 0) : γ u (i,j) = γ b (i,j) :=
    fixed hf hb hu (co i j) fun t ht _ hv => (every_input (hh t ht) hv i hi₂ j).2 hj
  ext ⟨i,j⟩
  fin_cases i
  · by_cases hj : j = 0
    · subst j
      change γ u (0,0) = γ b (0,0)
      linarith
    exact hi' 0 (by decide) j hj
  · by_cases hj : j = 0
    · subst j
      change γ u (1,0) = γ b (1,0)
      linarith
    exact hi' 1 (by decide) j hj
  · exact fixed hf hb hu (co 2 j) fun t ht _ hv =>
      zero_output (hh t ht) hv (reaches hf hi ht.1.le) j

end
end O92.Death

#print axioms O92.Death.finite_death
