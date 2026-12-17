module

public import MAISTiedBound

@[expose] public section

/-! Clipped projections, Proposition 6: a finite minimum over all axis sizes.
No attainment of an individual block infimum is assumed. -/
open MeasureTheory Set
open scoped BigOperators
namespace MAIS.AlignmentFrontier.Tied
noncomputable section

variable {m n : ℕ} {s : ℝ}

/-- The one-axis optimum, including the empty problem. -/
def F (d : ℕ) (s : ℝ) : ℝ := Q d 1 s

theorem F_zero (s : ℝ) : F 0 s = 0 := by
  apply le_antisymm
  · have h : Sparse (0 : Mat 0 1) := by simp [Sparse]
    change Q 0 1 s ≤ 0
    simpa [loss] using Q_le h 0 s
  · unfold F Q
    apply le_csInf
    · exact ⟨_,0,0,by simp [Sparse],rfl⟩
    · rintro _ ⟨W,b,_,rfl⟩
      exact lower _ _ _

private theorem coord_prob (hs : 0 ≤ s) (hs' : s ≤ 1) : IsProbabilityMeasure (coordinateLaw s) := by
  constructor
  simp only [coordinateLaw, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_add hs (sub_nonneg.mpr hs')]
  norm_num

theorem marginal (hs : 0 ≤ s) (hs' : s ≤ 1) {d : ℕ} (f : Fin d → Fin m)
    (hf : Function.Injective f) :
    MeasurePreserving (fun x : Fin m → ℝ => fun i => x (f i)) (inputLaw m s) (inputLaw d s) := by
  classical
  letI := coord_prob hs hs'
  let R := Set.range f
  let e : Fin d ≃ R := Equiv.ofInjective f hf
  let left := Measure.pi (fun _ : R => coordinateLaw s)
  let right := Measure.pi (fun _ : {i : Fin m // i ∉ R} => coordinateLaw s)
  letI : IsProbabilityMeasure right := by unfold right; infer_instance
  have hp : MeasurePreserving (fun x : Fin m → ℝ => fun i : R => x i) (inputLaw m s) left := by
    let h := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => coordinateLaw s) (· ∈ R)
    refine MeasurePreserving.comp (μa := inputLaw m s)
      (f := (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m => ℝ) (· ∈ R)))
      (measurePreserving_fst (μ := left) (ν := right)) ?_
    convert h using 1
    all_goals first | rfl | (unfold left right; congr 3; apply Subsingleton.elim)
  have he : MeasurePreserving (fun x : R → ℝ => fun i => x (e i)) left (inputLaw d s) := by
    let h := (measurePreserving_piCongrLeft (fun _ : R => coordinateLaw s) e).symm _
    exact h
  exact he.comp hp

abbrev Sizes (n : ℕ) := Fin n → ℕ
abbrev Pack (d : Sizes n) := (j : Fin n) × Fin (d j)
abbrev Blocks (d : Sizes n) := (j : Fin n) → Fin (d j) → ℝ

variable {d : Sizes n} (c : Pack d ≃ Fin m)
def gather (x : Fin m → ℝ) (j : Fin n) : Fin (d j) → ℝ := fun i => x (c ⟨j,i⟩)

def assemble (u : Blocks d) : Mat m n :=
  fun j i => if j = (c.symm i).1 then u (c.symm i).1 (c.symm i).2 else 0

def joinBias (b : Blocks d) (i : Fin m) : ℝ := b (c.symm i).1 (c.symm i).2

@[simp] theorem assemble_apply (u : Blocks d) (j k : Fin n) (i : Fin (d k)) :
    assemble c u j (c ⟨k,i⟩) = if j = k then u k i else 0 := by
  exact congrArg (fun p : Pack d => if j = p.1 then u p.1 p.2 else 0) (c.symm_apply_apply ⟨k,i⟩)

@[simp] theorem joinBias_apply (b : Blocks d) (j : Fin n) (i : Fin (d j)) :
    joinBias c b (c ⟨j,i⟩) = b j i := by
  exact congrArg (fun p : Pack d => b p.1 p.2) (c.symm_apply_apply ⟨j,i⟩)

theorem assemble_sparse (u : Blocks d) : Sparse (assemble c u) := by
  intro i j k
  obtain ⟨⟨l,r⟩,rfl⟩ := c.surjective i
  simp
  exact fun h _ h' _ => h.trans h'.symm

theorem assemble_mid (u : Blocks d) (j : Fin n) (x : Fin m → ℝ) :
    mid (assemble c u) x j = ∑ i, u j i * gather c x j i := by
  rw [mid, ← c.sum_comp, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j]
  · simp [gather]
  · intro k _ hkj
    simp [hkj.symm]
  · simp

theorem assemble_err (u b : Blocks d) (j : Fin n) (i : Fin (d j)) (x : Fin m → ℝ) :
    err (assemble c u) (joinBias c b) x (c ⟨j,i⟩) =
      err (fun _ : Fin 1 => u j) (b j) (gather c x j) i := by
  simp only [err, output, assemble_apply, assemble_mid, joinBias_apply, ite_mul,
             zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Fin.sum_univ_one]
  rfl

theorem assemble_risk (hs : 0 ≤ s) (hs' : s ≤ 1) (u b : Blocks d)
    (j : Fin n) (i : Fin (d j)) :
    risk s (assemble c u) (joinBias c b) (c ⟨j,i⟩) =
      risk s (fun _ : Fin 1 => u j) (b j) i := by
  have hf : Function.Injective (fun l : Fin (d j) => c ⟨j,l⟩) := by
    intro l l' h
    simpa using c.injective h
  have hp := marginal hs hs' _ hf
  let g := fun x => err (fun _ : Fin 1 => u j) (b j) x i
  have hg : Continuous g := err_cont _ _ _
  unfold risk
  simp_rw [assemble_err c]
  conv_rhs => rw [← hp.map_eq]
  exact (integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable).symm

theorem assemble_loss (hs : 0 ≤ s) (hs' : s ≤ 1) (u b : Blocks d) :
    loss s (assemble c u) (joinBias c b) =
      ∑ j, loss s (fun _ : Fin 1 => u j) (b j) := by
  rw [loss_eq_sum hs hs', ← c.sum_comp, Fintype.sum_sigma]
  simp_rw [assemble_risk c hs hs', loss_eq_sum hs hs']

theorem approx_F (s ε : ℝ) (hε : 0 < ε) (r : ℕ) :
    ∃ u b : Fin r → ℝ, loss s (fun _ : Fin 1 => u) b < F r s + ε := by
  have h : {a | ∃ (W : Mat r 1) (b : Fin r → ℝ), Sparse W ∧ loss s W b = a}.Nonempty :=
    ⟨_,0,0,by simp [Sparse],rfl⟩
  obtain ⟨_,⟨W,b,_,rfl⟩,hw⟩ := exists_lt_of_csInf_lt h (lt_add_of_pos_right (F r s) hε)
  refine ⟨W 0,b,?_⟩
  rw [show (fun _ : Fin 1 => W 0) = W by funext i; rw [Subsingleton.elim i 0]]
  exact hw

theorem Q_le_sum (hn : 0 < n) (hs : 0 ≤ s) (hs' : s ≤ 1) (hd : ∑ j, d j = m) :
    Q m n s ≤ ∑ j, F (d j) s := by
  classical
  obtain ⟨c⟩ := Fintype.card_eq.mp
    (show Fintype.card (Pack d) = Fintype.card (Fin m) by simp [Pack, Fintype.card_sigma,hd])
  by_contra! h
  let ε := (Q m n s - ∑ j, F (d j) s) / (n : ℝ)
  have hpos : (0:ℝ) < n := by exact_mod_cast hn
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hpos
  choose u b hu using fun j => approx_F s ε hε (d j)
  have hQ := Q_le (assemble_sparse c u) (joinBias c b) s
  rw [assemble_loss c hs hs'] at hQ
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hlt := hQ.trans_lt (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ => hu j))
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, show (n:ℝ)*ε = Q m n s - ∑ j, F (d j) s from mul_div_cancel₀ _ hpos.ne'] at hlt
  linarith

def sizes (f : Fin m → Fin n) : Sizes n := fun j => Fintype.card {i // f i = j}

def packOwner (f : Fin m → Fin n) : Pack (sizes f) ≃ Fin m :=
  (Equiv.sigmaCongrRight (fun j => (Fintype.equivFin {i // f i = j}).symm)).trans
    (Equiv.sigmaFiberEquiv f)

theorem packOwner_apply (f : Fin m → Fin n) (j : Fin n) (i : Fin (sizes f j)) :
    f (packOwner f ⟨j,i⟩) = j :=
  ((Fintype.equivFin {i // f i = j}).symm i).property

theorem sizes_sum (f : Fin m → Fin n) : ∑ j, sizes f j = m := by
  simpa [Pack, Fintype.card_sigma] using Fintype.card_congr (packOwner f)

theorem owner_lower (hn : 0 < n) (hs : 0 ≤ s) (hs' : s ≤ 1) {W : Mat m n}
    (hW : Sparse W) (b : Fin m → ℝ) :
    ∃ f : Fin m → Fin n, ∑ j, F (sizes f j) s ≤ loss s W b := by
  classical
  have ho : ∀ i, ∃ l, ∀ j, W j i ≠ 0 → j = l := by
    intro i
    by_cases h : ∃ j, W j i ≠ 0
    · obtain ⟨l,hl⟩ := h
      exact ⟨l,fun j hj => hW i j l hj hl⟩
    · exact ⟨⟨0,hn⟩,fun j hj => (h ⟨j,hj⟩).elim⟩
  choose f hf using ho
  let c := packOwner f
  let u : Blocks (sizes f) := fun j i => W j (c ⟨j,i⟩)
  let v : Blocks (sizes f) := fun j i => b (c ⟨j,i⟩)
  have hw : W = assemble c u := by
    funext j i
    obtain ⟨⟨k,r⟩,rfl⟩ := c.surjective i
    rw [assemble_apply]
    split
    · rename_i h
      subst k
      rfl
    · rename_i h
      by_contra h'
      exact h ((hf _ j h').trans (packOwner_apply f k r))
  have hb : b = joinBias c v := by
    funext i
    obtain ⟨⟨k,r⟩,rfl⟩ := c.surjective i
    rw [joinBias_apply]
  refine ⟨f,?_⟩
  rw [hw,hb,assemble_loss c hs hs']
  exact Finset.sum_le_sum fun j _ => Q_le
    (W := fun _ : Fin 1 => u j) (fun _ l k _ _ => Subsingleton.elim l k) (v j) s

/-- Exact decomposition, for positive width and all input sizes; empty blocks allowed. -/
theorem proposition6 (m : ℕ) (hn : 0 < n) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    IsLeast {a | ∃ d : Sizes n, (∑ j, d j) = m ∧ (∑ j, F (d j) s) = a} (Q m n s) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨f,_,hf⟩ := Finset.exists_min_image Finset.univ
    (fun g : Fin m → Fin n => ∑ j, F (sizes g j) s) Finset.univ_nonempty
  constructor
  · refine ⟨sizes f, sizes_sum f, le_antisymm ?_ (Q_le_sum hn hs hs' (sizes_sum f))⟩
    unfold Q
    apply le_csInf
    · exact ⟨_,0,0,by simp [Sparse],rfl⟩
    rintro _ ⟨W,b,hW,rfl⟩
    obtain ⟨g,hg⟩ := owner_lower hn hs hs' hW b
    exact (hf g (Finset.mem_univ g)).trans hg
  · rintro _ ⟨d,hd,rfl⟩
    exact Q_le_sum hn hs hs' hd

#print axioms F_zero
#print axioms proposition6

end
end MAIS.AlignmentFrontier.Tied
