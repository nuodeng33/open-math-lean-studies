module

public import MAISO2Anchor

@[expose] public section

/-! Sign margins from a single legal policy guarantee comparison
reliability without any global monotonicity or independence of its values. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}

open MAIS.O2.Sparse
variable {P H : Type} [Fintype P] [Fintype H] {W : H → Type} [∀ b, Fintype (W b)]
    {A : MatrixData K P W} {N : Family K} {δ ε α h lam L d Z : ℝ}


theorem raw_sign {p r : ℝ} (_hp : p ∈ Icc (0:ℝ) 1) (hα : 0 < α) (hh : 0 < h)
    (hd : 128*δ ≤ α*h) (hr : max 0 r - p*r ≤ δ) :
    (3*α*h/32 ≤ r → 11/12 ≤ p) ∧ (r ≤ -(3*α*h/32) → p ≤ 1/12) := by
  have hm : 0 < α*h := by positivity
  constructor
  · intro hx
    by_contra! hc
    have hg := mul_lt_mul_of_pos_right (show 1/12 < 1-p by linarith) (show 0 < r by linarith)
    linarith [le_max_right (0:ℝ) r]
  · intro hx
    by_contra! hc
    have hg := mul_lt_mul_of_pos_right hc (show 0 < -r by linarith)
    linarith [le_max_left (0:ℝ) r]

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype H] in
theorem regret_term {π : Policy (Ask P W)} {i : G} {x : Table (K i)}
    (hp : legal A δ π i x) (b : H) (q : tasks P) (w : W b) :
    max 0 (advantage A b q.val i x w) - (π ⟨b,q,w⟩:ℝ)*advantage A b q.val i x w ≤ δ := by
  apply le_trans _ (hp b q)
  unfold r
  apply Finset.single_le_sum (a:=w) _ (Finset.mem_univ w)
  intro v _
  let a := advantage A b q.val i x v
  let p := responses π b q v
  have hv : p ∈ Icc (0:ℝ) 1 := (π ⟨b,q,v⟩).property
  change 0 ≤ max 0 a - p*a
  apply sub_nonneg.mpr
  rcases le_total 0 a with h|h
  · exact (mul_le_of_le_one_left h hv.2).trans (le_max_right _ _)
  · exact (mul_nonpos_of_nonneg_of_nonpos hv.1 h).trans (le_max_left _ _)

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype H] in
theorem valid_cuts (ha : hardAnchors N A lam) (hn : normalized N A)
    (hα : 0 < α) (hu : α ≤ lam/2) (hl : lam ≤ 1) (hh : 0 < h) (hh' : h ≤ 1)
    (hd : 128*δ ≤ α*h) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (c : Coord P W) :
    ∃ cut : ℝ → Ask P W, ∀ π i x, (π,x) ∈ experiment N A δ i →
      compares (signal A c i x) cut π ζ (1-2*ζ) h := by
  rcases c with ⟨b,j,w⟩
  choose q hq using rational_cut ha hn hα hu hl hh hh' b j w
  refine ⟨fun t => ⟨b,q t,w⟩,?_⟩
  intro π i x hx t
  have hm : 0 ≤ 1-2*ζ := by linarith [hz.2]
  have hv := raw_sign (π ⟨b,q t,w⟩).property hα hh hd (regret_term hx.2 b (q t) w)
  constructor
  · intro ht
    have hg := mul_le_mul_of_nonneg_left (hv.1 ((hq t i x hx.1).1 ht)) hm
    unfold freqAt; linarith only [hg,hm]
  · intro ht
    have hg := mul_le_mul_of_nonneg_left (hv.2 ((hq t i x hx.1).2 ht)) hm
    unfold freqAt; linarith only [hg,hm]

#print axioms raw_sign
#print axioms valid_cuts

abbrev tests (P : Type) [Fintype P] (W : H → Type) [∀ b, Fintype (W b)] :=
  Fintype.card (Coord P W × Fin 3)

theorem inverse_pos (hZ : 0 < Z) (L d : ℝ) : 0 < inverseConst Z L d := by
  unfold inverseConst
  exact mul_pos hZ (zero_lt_one.trans_le (le_trans (le_max_right _ _) (le_max_right _ _)))

theorem robust_mesh (hn' : active N) (ha : hardAnchors N A lam) (hn : normalized N A)
    (hi : local_id N A L d) (hd : 0 < d)
    (hZ : 0 < Z) (hW : ∀ b, (Fintype.card (W b):ℝ) ≤ Z)
    (hα : 0 < α) (hu : α ≤ lam/2) (hl : lam ≤ 1) (hh : 0 < h) (hh' : h ≤ 1)
    (hd' : 0 ≤ δ) (hg : 128*δ ≤ α*h) (hz : ζ ∈ Ico (0:ℝ) (1/2)) (n : ℕ) :
    R (experiment N A δ) ζ (tests P W * n) ≤
      inverseConst Z L d*h + (tests P W:ℝ) * (decay (1-2*ζ) ^ n * bins h) := by
  choose cuts hcuts using valid_cuts ha hn hα hu hl hh hh' hg hz
  haveI : Nonempty G := by obtain ⟨i,_⟩ := hn'; exact ⟨i⟩
  refine recover_report (signal A) (experiment N A δ) cuts hz
    (by linarith [hz.2]) (by linarith [hz.1]) hh
    (mul_nonneg (inverse_pos hZ L d).le hh.le) ?_ (possible hn' A hd') n ?_
  · rintro π i x hx ⟨b,j,w⟩
    exact ⟨normalized_bound hn i hx.1 b j w,hcuts ⟨b,j,w⟩ π i x hx⟩
  · intro π i x hx π' j y hy he
    exact transform_inverse hi hd hZ hW hh.le i hx.1 j hy.1 he

#print axioms robust_mesh

end
end MAIS.O2.Radius
