import ParityChartPolyJac

/-! The log distortion of a folded block costs a geometric sum.
The constant H/(μ−1) is independent of the chosen word length. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace Classical
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

namespace WeakBlocks
variable {ι : Type} [Fintype ι] (Q : WeakBlocks ι)

theorem word_inverse_lip {μ : ℝ} (hμ : 0<μ)
    (hX : ∀ a x, x∈Q.cell a → ∀ y∈Q.cell a,
      μ*dist x y≤dist (Q.move a x) (Q.move a y))
    (w : List ι) {x y : Plane} (hx : x∈Q.wordCell w) (hy : y∈Q.wordCell w) :
    dist x y≤ μ⁻¹^w.length * dist (Q.wordMove w x) (Q.wordMove w y) := by
  induction w generalizing x y with
  | nil => simp [wordMove,wordMat,projMap,projDen,projNum,hpoint]
  | cons a w IH =>
    have he : dist x y≤μ⁻¹ * dist (Q.move a x) (Q.move a y) := by
      simpa [←mul_assoc,inv_mul_cancel₀ hμ.ne',one_mul] using
        mul_le_mul_of_nonneg_left (hX a x hx.1 y hy.1) (inv_nonneg.mpr hμ.le)
    change dist x y ≤ μ⁻¹ ^ (List.length (a::w)) *
      dist (projMap (Q.wordMat (a::w)).toContinuousLinearMap x)
        (projMap (Q.wordMat (a::w)).toContinuousLinearMap y)
    rw [Q.wordMat_map_cons _ _ hx,Q.wordMat_map_cons _ _ hy,List.length_cons,pow_succ',mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (IH hx.2 hy.2) (inv_nonneg.mpr hμ.le))

theorem wordJac_pos (hp : ∀ a x, x∈Q.cell a → 0<Q.oneJac a x)
    (w : List ι) {x : Plane} (hx : x∈Q.wordCell w) : 0<Q.wordJac w x := by
  induction w generalizing x with
  | nil => rw [Q.wordJac_nil]; exact zero_lt_one
  | cons a w IH => rw [Q.wordJac_cons _ _ hx]; exact mul_pos (hp a x hx.1) (IH hx.2)

theorem word_logdist {μ H : ℝ} (hμ : 1<μ) (hH : 0≤H)
    (hX : ∀ a x, x∈Q.cell a → ∀ y∈Q.cell a,
      μ*dist x y≤dist (Q.move a x) (Q.move a y))
    (hp : ∀ a x, x∈Q.cell a → 0<Q.oneJac a x)
    (hLog : ∀ a x, x∈Q.cell a → ∀ y∈Q.cell a,
      |log (Q.oneJac a x)-log (Q.oneJac a y)|≤H*dist x y)
    (w : List ι) {x y : Plane} (hx : x∈Q.wordCell w) (hy : y∈Q.wordCell w) :
    |log (Q.wordJac w x)-log (Q.wordJac w y)|≤
        H/(μ-1)*(1-μ⁻¹^w.length)*dist (Q.wordMove w x) (Q.wordMove w y) := by
  have hm : 0 < μ := zero_lt_one.trans hμ
  have hK : H/(μ-1)*(1-μ⁻¹)=H*μ⁻¹ := by
    field_simp [hm.ne',(sub_pos.mpr hμ).ne'] <;> ring
  induction w generalizing x y with
  | nil => simp [Q.wordJac_nil]
  | cons a w IH =>
    have hi := Q.word_inverse_lip hm hX (a::w) hx hy
    have hLogxy := hLog a x hx.1 y hy.1
    have hTail := IH hx.2 hy.2
    have hTermx : Q.wordMove (a::w) x=Q.wordMove w (Q.move a x) :=
      Q.wordMat_map_cons a w hx
    have hTermy : Q.wordMove (a::w) y=Q.wordMove w (Q.move a y) :=
      Q.wordMat_map_cons a w hy
    rw [hTermx,hTermy,List.length_cons] at hi ⊢
    rw [Q.wordJac_cons _ _ hx,Q.wordJac_cons _ _ hy,
      Real.log_mul (hp a x hx.1).ne' (Q.wordJac_pos hp w hx.2).ne',
      Real.log_mul (hp a y hy.1).ne' (Q.wordJac_pos hp w hy.2).ne']
    let Δ := dist (Q.wordMove w (Q.move a x)) (Q.wordMove w (Q.move a y))
    change dist x y ≤ μ⁻¹^(w.length+1)*Δ at hi
    change _ ≤ H/(μ-1)*(1-μ⁻¹^w.length)*Δ at hTail
    change _ ≤ H/(μ-1)*(1-μ⁻¹^(w.length+1))*Δ
    have h := (mul_le_mul_of_nonneg_left hi hH)
    calc
      _ = |(log (Q.oneJac a x)-log (Q.oneJac a y)) +
          (log (Q.wordJac w (Q.move a x))-log (Q.wordJac w (Q.move a y)))| := by congr 1; ring
      _ ≤ |log (Q.oneJac a x)-log (Q.oneJac a y)| +
          |log (Q.wordJac w (Q.move a x))-log (Q.wordJac w (Q.move a y))| := abs_add_le _ _
      _ ≤ H*(μ⁻¹^(w.length+1)*Δ) + H/(μ-1)*(1-μ⁻¹^w.length)*Δ :=
        add_le_add (hLogxy.trans h) hTail
      _ = _ := by
        simp only [pow_succ]
        have hh := congrArg (fun a : ℝ => a * μ⁻¹^w.length * Δ) hK
        dsimp only at hh
        nlinarith only [hh]

theorem folded_distort {μ H : ℝ} (hμ : 1<μ) (hH : 0≤H)
    (hX : ∀ a x, x∈Q.cell a → ∀ y∈Q.cell a,
      μ*dist x y≤dist (Q.move a x) (Q.move a y))
    (hp : ∀ a x, x∈Q.cell a → 0<Q.oneJac a x)
    (hLog : ∀ a x, x∈Q.cell a → ∀ y∈Q.cell a,
      |log (Q.oneJac a x)-log (Q.oneJac a y)|≤H*dist x y)
    {k : ℕ} (w : Fin k → ι) {x y : Plane}
    (hx : x∈(Q.folded k).cell w) (hy : y∈(Q.folded k).cell w) :
    (Q.folded k).J w ((Q.folded k).F w x) * exp (H/(μ-1)*dist x y) ≤
      exp (H/(μ-1)*dist ((Q.folded k).F w x) ((Q.folded k).F w y)) *
      (Q.folded k).J w ((Q.folded k).F w y) := by
  let v := List.ofFn w
  let C := H/(μ-1)
  change Q.wordJac v x * exp (C*dist x y) ≤
    exp (C*dist (Q.wordMove v x) (Q.wordMove v y))*Q.wordJac v y
  have hx' : x∈Q.wordCell v := hx
  have hy' : y∈Q.wordCell v := hy
  obtain h₁ := Q.wordJac_pos hp v hx'
  obtain h₂ := Q.wordJac_pos hp v hy'
  have hg := Q.word_logdist hμ hH hX hp hLog v hx' hy'
  have hE := Q.word_inverse_lip (zero_lt_one.trans hμ) hX v hx' hy'
  have hC : 0≤C := div_nonneg hH (sub_nonneg.mpr hμ.le)
  have hh := mul_le_mul_of_nonneg_left hE hC
  rw [←Real.log_le_log_iff (mul_pos h₁ (exp_pos _)) (mul_pos (exp_pos _) h₂),
    Real.log_mul h₁.ne' (exp_pos _).ne',Real.log_mul (exp_pos _).ne' h₂.ne',log_exp,log_exp]
  have hgg := le_trans (le_abs_self _) hg
  change _ ≤ C*(1-μ⁻¹^v.length)*dist (Q.wordMove v x) (Q.wordMove v y) at hgg
  linarith only [hgg,hh]

end WeakBlocks
#print axioms WeakBlocks.folded_distort


end MAIS.CoinLine.ParityChart
