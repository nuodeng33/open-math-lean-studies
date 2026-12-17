module

public import MAISScalarFrontier
public import MAISBalancedMinimum

@[expose] public section

/-! Proposition 9. Scaling the biases *with* the squared magnitudes makes
the required perturbation a single quadratic even at α = √2. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical Topology
namespace MAIS.AlignmentFrontier.Tied.Recovery
noncomputable section
variable {m t d : ℕ} {s α ε c : ℝ}

def curve (s t : ℝ) := 2*((1-s)/3 - 2*t*Pair.HC s (1-s) + t^2*Pair.HH s (1-s))

theorem curve_exact (hs : 0 < s) (hs' : s < 1) {u : ℝ} (hu : 0 ≤ u) :
    pairExpectation s (tiedLoss (Real.sqrt u) (-Real.sqrt u) (u*(1-s)) (u*(1-s))) =
    curve s u := by
  rw [← Pair.balanced,Pair.balanced_rows hs hs' hu,Pair.row_eval hs hs' hu]
  exact (two_mul _).symm

theorem perturb (hs : 0 < s) (hs' : s < 1) (ha' : α ≤ Real.sqrt 2) :
    ∃ w b : ℝ, 0 < w ∧ α/2 < w ∧ pairExpectation s (tiedLoss w (-w) b b) < variance s := by
  have hx : curve s (1/2) < variance s := by
    rw [← curve_exact hs hs' (by norm_num : (0:ℝ) ≤ 1/2),opposite _ _ (by norm_num)]
    convert clipped_pair_strict s hs hs' using 2
    funext x y
    unfold clippedLoss
    ring_nf
  have hc : Continuous (curve s) := by unfold curve; fun_prop
  have he : ∀ᶠ u in 𝓝[>] (1/2:ℝ), curve s u < variance s :=
    hc.continuousAt.continuousWithinAt.eventually (gt_mem_nhds hx)
  obtain ⟨u,hu,hl⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (1/2:ℝ))).and he).exists
  change (1/2:ℝ) < u at hu
  have hp : 0 < u := by linarith
  refine ⟨Real.sqrt u,u*(1-s),Real.sqrt_pos.mpr hp,?_,?_⟩
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      Real.sq_sqrt hp.le,Real.sqrt_pos.mpr hp]
  · rwa [curve_exact hs hs' hp.le]

theorem two_placement (e : Slot 1 t ≃ Fin m) {a : ℝ} (hw : 0 < a) (ha : α/2 < a)
    (σ : Bool) (i : Fin m) (hi : 0 < sign σ * stack e a 0 i) :
    i = (if σ then e (.inl 0) else e (.inr (.inl 0))) ∧ α/2 < sign σ * stack e a 0 i := by
  have hn := not_lt.mpr hw.le
  obtain ⟨r,rfl⟩ := e.surjective i
  rcases r with j|(j|j)
  · have hz : j = 0 := Subsingleton.elim _ _
    subst j
    cases σ <;> simp [sign,stack,entry,ha,hn] at hi ⊢
  · have hz : j = 0 := Subsingleton.elim _ _
    subst j
    cases σ <;> simp [sign,stack,entry,ha,hn] at hi ⊢
  · simp [stack,entry] at hi

theorem comparison (hm : 2 ≤ m) (hd : 2 ≤ d)
    (hs : 0 < s) (hs' : s < 1) (ha : 0 < α) (ha' : α ≤ Real.sqrt 2)
    (he : 0 ≤ ε) (he' : ε < 1) (hc : 0 ≤ c) (hc' : c < 1) :
    Qrec m d s α ε < Prec m d s α ε c ∧
    Prec m d s α ε c = ((m-1:ℕ):ℝ)*variance s := by
  rw [mono_attain hm hd hs hs' ha ha' he he' hc hc']
  obtain ⟨a,b,hw,hh,hpair⟩ := perturb hs hs' ha'
  obtain ⟨e⟩ : Nonempty (Slot 1 (m-2) ≃ Fin m) := Fintype.card_eq.mp (by
    simp only [Slot,Fintype.card_sum,Fintype.card_fin]
    omega)
  have hr : Recovers (stack e a 0) d s α ε :=
    recovered_placement hs hs' ha he he' hd
      (fun σ => if σ then e (.inl 0) else e (.inr (.inl 0))) (two_placement e hw hh)
  have hu : Qrec m d s α ε ≤ loss s (stack e a) (offsets e s b) := by
    unfold Qrec
    refine csInf_le ?_ ⟨stack e a,offsets e s b,stack_sparse e a,hr,rfl⟩
    refine ⟨0,?_⟩
    rintro _ ⟨W,z,_,_,rfl⟩
    exact lower s W z
  rw [stack_loss e hs.le hs'.le] at hu
  refine ⟨hu.trans_lt ?_,rfl⟩
  rw [show m-1 = m-2+1 by omega,Nat.cast_add,Nat.cast_one,one_mul,add_mul,one_mul]
  exact add_lt_add_right hpair _

/-- Both clauses of Proposition 9 and the two agreement cases in its proof. -/
theorem proposition9 (m d : ℕ) (hs : 0 < s) (hs' : s < 1)
    (ha : 0 < α) (he : 0 ≤ ε) (he' : ε < 1) :
    (∀ w : Fin m → ℝ, Recovers w d s α ε ↔
      Thin w ∧ Fintype.card (signs w) ≤ d ∧ ∀ σ ∈ signs w, α/2 < height w σ) ∧
    (2 ≤ m → 2 ≤ d → α ≤ Real.sqrt 2 → ∀ c ∈ Ico (0:ℝ) 1,
      Qrec m d s α ε < Prec m d s α ε c ∧
      Prec m d s α ε c = ((m-1:ℕ):ℝ)*variance s) ∧
    Qrec m d s α ε = Prec m d s α ε 1 ∧
    (d = 1 → ∀ c ∈ Icc (0:ℝ) 1, Qrec m d s α ε = Prec m d s α ε c) :=
  ⟨fun w => scalar_criterion w d hs hs' ha he he',
   fun hm hd ha' _ h => comparison hm hd hs hs' ha ha' he he' h.1 h.2,
   frontiers_equal m d hs hs' ha zero_le_one (.inl rfl) ε,
   fun hd _ h => frontiers_equal m d hs hs' ha h.1 (.inr hd) ε⟩

#print axioms comparison
#print axioms proposition9

end
end MAIS.AlignmentFrontier.Tied.Recovery
