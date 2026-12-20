module
public import StripAction
@[expose] public section

/-! The strip argument summed over the actual escaping subnetwork.
Bounded offsets need not be fixed, independent or of constant sign. -/
open Real Filter Topology
noncomputable section
namespace MAIS.CoinLine.Mixed.Geometry

variable {m L : ℕ} {S : Net m} {j : Fin m} {ε η s : ℝ} {r q : Row}
variable {z μ ω : ℝ} {a : Datum L}
variable {D : ℕ → Net m} {K : Finset (Fin m)} {σ : Fin m → ℝ} {C : ℝ}

def part (K : Finset (Fin m)) (S : Net m) (x : Point) := ∑ j ∈ K, P (S j) x
def F (L : ℕ) (K : Finset (Fin m)) (S : Net m) := part K S (probe L)
def total (L : ℕ) (K : Finset (Fin m)) (σ : Fin m → ℝ) (S : Net m) :=
  ∑ j ∈ K, H L (σ j) (S j)
def down (K : Finset (Fin m)) (σ : Fin m → ℝ) (S : Net m) :=
  ∑ j ∈ K, Dn (σ j) (S j)

theorem split_f (S : Net m) (K : Finset (Fin m)) (x : Point) :
    f S x = part K S x + part Kᶜ S x :=
  (Finset.sum_add_sum_compl K (fun j => P (S j) x)).symm

def lit (L : ℕ) (K : Finset (Fin m)) (σ : Fin m → ℝ) (S : Net m) :=
  ∀ j ∈ K, Ready L (σ j) (S j)
def offset (L : ℕ) (K : Finset (Fin m)) (S : Net m) (C : ℝ) :=
  ∀ i : Datum L, -C ≤ part Kᶜ S (x i)

theorem lit.totals (u : lit L K σ S) :
    0 ≤ down K σ S ∧ down K σ S ≤ total L K σ S :=
  ⟨Finset.sum_nonneg fun j hj => (u j hj).size.1,
   Finset.sum_le_sum fun j hj => (u j hj).size.2⟩

theorem lit.compare (u : lit L K σ S) (v : Regime L ε η) {i : Datum L} (hg : good i) :
    coeff i * (F L K S + total L K σ S / 16) ≤ part K S (x i) := by
  unfold F part total
  rw [Finset.sum_div,←Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => (u j hj).compare v hg

theorem lit.clamp (u : lit L K σ S) (v : Rate L ε η ω μ z a) (oh : offset L K S C)
    (big : 32 * B L * (C + 1/z) ≤ total L K σ S)
    (strip : -total L K σ S / 32 ≤ F L K S) : Chilled ε ω z a S := by
  apply threshold v
  intro i hi
  have hh := u.compare v.toRegime hi
  have hp := u.totals.1.trans u.totals.2
  have h1 : C + 1/z ≤ 1 / B L * (total L K σ S / 32) := by
    rw [one_div (B L),inv_mul_eq_div]
    exact (le_div_iff₀ (bpos L)).mpr (by linarith only [big])
  have h2 := mul_le_mul (coeff_bounds v.toRegime i).1
    (show total L K σ S/32 ≤ F L K S + total L K σ S/16 by linarith)
    (show 0 ≤ total L K σ S / 32 by positivity) (coeff_pos v.toRegime i).le
  rw [split_f S K]
  linarith only [h1,h2,hh,oh i]

theorem lit.jump (u : lit L K σ S) (v : Regime L ε η) :
    F L K (update L ε η S) - F L K S ≤ total L K σ S / 40 := by
  unfold F part total
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  exact Finset.sum_le_sum fun j hj => (u j hj).toHot.jump v
    (motion v.toValid (u j hj).sign (u j hj).read)

theorem lit.contract (u : lit L K σ S) (v : Rate L ε η ω μ z a)
    (ch : Chilled ε ω z a S) :
    F L K (update L ε η S) ≤ (1-μ) * F L K S - μ/16 * down K σ S := by
  unfold F part down
  rw [Finset.mul_sum, Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun j hj => signed_hit v ch (u j hj)

theorem falls {b : ℝ} {Y : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, Y (n+1) ≤ b ∨ Y (n+1) ≤ Y n-1) :
    ∀ᶠ n in atTop, Y n ≤ b := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 h
  have hl (n : ℕ) (hn : k ≤ n) : Y n ≤ b ∨ Y n ≤ Y k + k - n := by
    induction n, hn using Nat.le_induction with
    | base => right;linarith
    | succ n hn ih =>
      rcases hk n hn with h1|h1
      · exact .inl h1
      rcases ih with h2|h2
      · left;linarith
      · right;push_cast;linarith
  obtain ⟨l,hl'⟩ := exists_nat_gt (Y k + k - b)
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop l] with n hn hn'
  exact (hl n hn).elim id (fun h' => by linarith [Nat.cast_le (α:=ℝ) |>.mpr hn'])

structure Blaze (L : ℕ) (σ : Fin m → ℝ) (K : Finset (Fin m)) (D : ℕ → Net m) :
    Prop where
  up : ∀ j ∈ K, escapes (σ j) (rows D j)
  lit_tail : ∀ᶠ n in atTop, lit L K σ (D n)

theorem Blaze.grows (b : Blaze L σ K D) {j : Fin m} (hj : j ∈ K) :
    Tendsto (fun n => A (σ j) (D n j)*T (σ j) (D n j)) atTop atTop := by
  refine tendsto_atTop.2 fun t => ?_
  filter_upwards [b.lit_tail,(b.up j hj).eventually (eventually_ge_atTop 2),
    (b.up j hj).eventually (eventually_ge_atTop t)] with n hn h1 h2
  have ha : 1 ≤ A (σ j) (D n j) := by
    unfold rows at h1
    linarith only [(hn j hj).base,h1]
  exact le_trans h2 (le_mul_of_one_le_left (hn j hj).pos.le ha)

theorem Blaze.negative (b : Blaze L σ K D) (v : Rate L ε η ω μ z a)
    (d : Runs L ε η D) (ho : ∀ᶠ n in atTop, offset L K (D n) C)
    (hneg : ∃ j ∈ K, σ j = -1) :
    Tendsto (fun n => F L K (D n)) atTop atBot := by
  obtain ⟨j,hj,hs⟩ := hneg
  have hg : Tendsto (fun n => down K σ (D n)) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (b.grows hj)
    filter_upwards [b.lit_tail] with n hn
    have he : A (σ j) (D n j) * T (σ j) (D n j) = Dn (σ j) (D n j) := by simp [Dn,hs]
    rw [he]
    exact Finset.single_le_sum (f:=fun k => Dn (σ k) (D n k)) (fun k hk => (hn k hk).size.1) hj
  refine tendsto_atBot.2 fun t => falls ?_
  filter_upwards [b.lit_tail,ho,hg.eventually (eventually_ge_atTop (32*B L*(C+1/z))),
    hg.eventually (eventually_ge_atTop (-160*t)),
    hg.eventually (eventually_ge_atTop (16*((1-μ*t)/μ)))] with n hn hw h1 h2 h3
  rw [d n]
  have ht := hn.totals.2
  by_cases strip : -total L K σ (D n)/32 ≤ F L K (D n)
  · have ch := hn.clamp v hw (h1.trans ht) strip
    have hr := hn.contract v ch
    have ht' : 1-μ*t ≤ down K σ (D n)/16*μ := (div_le_iff₀ v.mp).mp (by linarith only [h3])
    rcases le_total (F L K (D n)) t with hx|hx
    · left
      linarith only [hr,ht',mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr v.ml)]
    · right
      linarith only [hr,ht',mul_le_mul_of_nonneg_left hx v.mp.le]
  · left
    linarith only [strip,hn.jump v.toRegime,ht,h2]

theorem lit.nonnegative (u : lit L K σ S) (hpos : ∀ j ∈ K, σ j = 1)
    (x : Point) : 0 ≤ part K S x := by
  refine Finset.sum_nonneg fun j hj => mul_nonneg ?_ (le_max_right _ _)
  simpa [A,hpos j hj] using (u j hj).read.le

theorem Blaze.positive (b : Blaze L σ K D) (v : Rate L ε η ω μ z a)
    (d : Runs L ε η D) (ho : ∀ᶠ n in atTop, offset L K (D n) C)
    (hpos : ∀ j ∈ K, σ j = 1) :
    ∀ᶠ n in atTop, F L K (D n) = 0 := by
  have hη := v.pos
  have hω := v.wp
  have hall : ∀ᶠ n in atTop, ∀ j ∈ K, w L (D n j) ≤ 0 := by
    refine (eventually_all_finset K).2 fun j hj => falls ?_
    filter_upwards [b.lit_tail,ho,
      (b.grows hj).eventually (eventually_ge_atTop (32*B L*(C+1/z))),
      (b.up j hj).eventually (eventually_ge_atTop (4/(η*ω)))] with n hn hw h1 h2
    have u := (hn j hj).toHot
    rw [hpos j hj] at u
    rw [d n]
    by_cases hx : near L (D n j)
    · right
      have ht : 32*B L*(C+1/z) ≤ total L K σ (D n) := by
        have he : A (σ j) (D n j) * T (σ j) (D n j) = H L (σ j) (D n j) :=
          (if_pos (Or.inr hx)).symm
        refine h1.trans (he.le.trans ?_)
        exact Finset.single_le_sum (f:=fun k => H L (σ k) (D n k))
          (fun k hk => ((hn k hk).size.1.trans (hn k hk).size.2)) hj
      have hs : -total L K σ (D n)/32 ≤ F L K (D n) := by
        have hp : 0 ≤ F L K (D n) := hn.nonnegative hpos _
        linarith only [hn.totals.1,hn.totals.2,hp]
      have ch := hn.clamp v hw ht hs
      have he : 4/(η*ω) ≤ 2*(D n j).1 := by
        simpa [A,hpos j hj] using h2.trans (hn j hj).base
      linarith only [positive_fall v ch u hx,(div_le_iff₀ (by positivity)).mp he]
    · left
      have ma := motion v.toValid u.sign u.read
      exact (max_eq_right_iff.mp (u.far v.toRegime ma hx).2.1)
  filter_upwards [hall] with n hn
  exact Finset.sum_eq_zero (fun j hj => by change (D n j).1 * max (w L (D n j)) 0 = 0; rw [max_eq_right (hn j hj),mul_zero])

#print axioms Blaze.positive
#print axioms Blaze.negative

end MAIS.CoinLine.Mixed.Geometry
