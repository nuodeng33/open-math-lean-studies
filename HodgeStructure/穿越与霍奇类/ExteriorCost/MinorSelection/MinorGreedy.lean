import MinorCurves

/-! Sum the degree deficits for a single chosen column set over every twist.
The vector bundle, the monad and the evaluation ranks are geometric inputs. -/

namespace MinorSelection

structure Profile (A B G D S : Slots) (lo : ℤ) (t : ℕ) : Prop where
  ranA : A.range lo t
  ranB : B.range lo t
  ranG : G.range lo t
  ranD : D.range lo t
  ranS : S.range lo t
  left : A.width + G.width + D.width = B.width
  size : S.width = G.width
  degree : A.sum + G.sum + D.sum = B.sum
  second : A.cost + G.cost = B.cost
  eval : ∀ i < t, G.active (lo+i) - S.active (lo+i) ≤
          A.dimension (lo+i) + G.dimension (lo+i) +
          D.dimension (lo+i) - B.dimension (lo+i)

theorem greedy (A B G D S : Slots) (lo : ℤ) (t : ℕ)
    (p : Profile A B G D S lo t) :
    2*(G.sum - S.sum) ≤ D.cost := by
  have h := sum_le (f := fun i => G.active (lo+i) - S.active (lo+i))
    (g := fun i => A.dimension (lo+i) + G.dimension (lo+i) +
      D.dimension (lo+i) - B.dimension (lo+i)) t p.eval
  rw [fold_sub, fold_sub, fold_add, fold_add] at h
  have h2 := mul_le_mul_of_nonneg_left h (by decide : (0:ℤ) ≤ 2)
  rw [mul_sub, mul_sub, mul_add, mul_add,
    active_sum G lo t p.ranG, active_sum S lo t p.ranS,
    dimension_sum A lo t p.ranA, dimension_sum G lo t p.ranG,
    dimension_sum D lo t p.ranD, dimension_sum B lo t p.ranB] at h2
  rw [p.size, ← p.left, ← p.degree, ← p.second] at h2
  push_cast at h2
  ring_nf at h2 ⊢
  exact h2

structure PencilInput (g u : Seq) (D : Slots) : Prop where
  smaller : ∀ i, i ≤ D.width → total u i ≤ total g i
  complete : total u D.width = total g D.width
  sorted : ∀ i, i+1 < D.width → D.deg (i+1) ≤ D.deg i
  squares : -total g D.width ≤
      2*total (fun i => u i * D.deg i) D.width -
        total (fun i => D.deg i * D.deg i) D.width

theorem meeting (g u : Seq) (A B G D S : Slots) (lo : ℤ) (t : ℕ)
    (p : Profile A B G D S lo t) (r : PencilInput g u D)
    (L : ℤ) (hv : spread g D.width = 2*L) :
    G.sum - S.sum ≤ 4*L := by
  have h := greedy A B G D S lo t p
  have h' := pencil g u D.deg D.width r.smaller r.complete r.sorted r.squares
  unfold Slots.cost at h
  omega

theorem on_line (A B G D S : Slots) (lo : ℤ) (t : ℕ)
    (p : Profile A B G D S lo t) (L : ℤ) (hv : D.cost = 2*L) :
    G.sum - S.sum ≤ L := by
  have := greedy A B G D S lo t p
  omega

theorem sheets (b : Seq) (n : ℕ) :
    spread (fun i => b i/2) n + spread (fun i => (b i-1)/2) n =
      2 * total (fun i => b i^2 / 4) n := by
  unfold spread
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    rw [add_add_add_comm, ih, double_cover, mul_add]

theorem quadric (g u b : Seq) (n : ℕ)
    (A B G D S : Slots) (lo : ℤ) (t : ℕ)
    (p : Profile A B G D S lo t) (r : PencilInput g u D)
    (hs : spread g D.width =
      spread (fun i => b i/2) n + spread (fun i => (b i-1)/2) n) :
    G.sum - S.sum ≤ 4 * total (fun i => b i^2 / 4) n := by
  exact meeting g u A B G D S lo t p r _ (hs.trans (sheets b n))

end MinorSelection
