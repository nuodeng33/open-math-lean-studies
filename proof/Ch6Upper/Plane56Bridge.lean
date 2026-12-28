module
public import Ch6Upper.Plane56Bounds
public import Ch6Upper.Plane56Estimates
public import Ch6Upper.Plane56Slope

@[expose] public section

/-! Both boxes use the same dyadic radius and preconditioned estimates. -/
namespace Ch6Upper.Plane56
open Ch6Upper.Dyadic224 JetWords.LowPlane
noncomputable section
set_option maxRecDepth 20000
set_option exponentiation.threshold 512
set_option maxHeartbeats 4600000

def delta : ℝ := 1 / 2^72

def midpoint (p : List Int) : VecN 55 :=
  fun j => (listGetInt p j.val : ℝ) / U224R

def closed (p : List Int) (z : VecN 55) := ∀ i, |z i - midpoint p i| ≤ delta

def interiorBalls (p : List Int) : List B224 :=
  p.map fun c => ⟨c, (2 : Int)^152⟩

theorem unit_weight (i : Fin 55) : ((listGetInt weights i.val : ℝ) / 1) = 1 := by
  have h : listGetInt weights i.val = 1 := by fin_cases i <;> decide
  rw [h]
  norm_num

private theorem mapped (f : Int → B224) :
    ∀ (p : List Int) (i : ℕ), i < p.length →
      (p.map f).getD i bZero = f (listGetInt p i)
  | [], _, h => by simp at h
  | _::_, 0, _ => rfl
  | _::xs, i+1, h => mapped f xs i (Nat.lt_of_succ_lt_succ h)

private theorem get_eq : ∀ (p : List B224) (i : ℕ), pGet p i = p.getD i bZero
  | [], i => by cases i <;> rfl
  | _::_, 0 => rfl
  | _::xs, i+1 => get_eq xs i

private theorem take_eq :
    ∀ (p : List B224) (n i : ℕ), i < n → pGet (p.take n) i = pGet p i
  | _, 0, _, h => by omega
  | [], _+1, i, _ => by cases i <;> rfl
  | _::_, _+1, 0, _ => rfl
  | _::xs, n+1, i+1, h => take_eq xs n i (Nat.lt_of_succ_lt_succ h)

theorem center_coeff (i : Fin 55) : center i = if i.val = 3 then 1 else 0 := by
  unfold center target
  split
  · simp [show i.val ≠ 3 by omega]
  · rfl

theorem at_center {p : List Int} (hp : p.length = 55) :
    ∀ j : Fin 55, ((p.map bPoint).getD j.val bZero).Mem (midpoint p j) := by
  intro j
  rw [mapped _ _ _ (by rw [hp];exact j.isLt)]
  exact bPoint_mem _

theorem on_ball {p : List Int} (hp : p.length = 55)
    {z : VecN 55} (hz : closed p z) :
    ∀ j : Fin 55, ((interiorBalls p).getD j.val bZero).Mem (z j) := by
  intro j
  unfold interiorBalls
  rw [mapped _ _ _ (by rw [hp];exact j.isLt)]
  unfold B224.Mem
  have h : (((2:Int)^152 : Int) : ℝ) / U224R = delta := by
    norm_num [U224R,delta]
  change |z j - midpoint p j| ≤ (((2:Int)^152 : Int) : ℝ) / U224R
  rw [h]
  exact hz j

structure ChartBranch (p : List Int) (ψ : VecN 55 → VecN 55) (δ : ℝ) : Prop
    extends InverseData ψ δ where
  stays : ∀ w : VecN 55, (∀ i, |w i - center i| < δ) → closed p (ψ w)
  regular : ∀ w : VecN 55, (∀ i, |w i - center i| < δ) →
    Function.Bijective (fderiv ℝ chart (ψ w))

theorem inverse_branch (p : List Int) (hp : p.length = 55)
    (mat : List (List Int)) (rows : List B224) (cols : List (List B224))
    (step : rows = (residual (p.map bPoint)).take 55)
    (jac : ∀ k : Fin 55, column (interiorBalls p) k.val = listGetRowB224 cols k.val)
    (hcert : checkWeightedCert224 55 mat rows cols weights invNum 1 stepNum 1 errNum 1 = true) :
    ∃ ψ δ, ChartBranch p ψ δ := by
  have hc : ∀ i : Fin 55, (pGet rows i.val).Mem (chart (midpoint p) i - center i) := by
    intro i
    rw [center_coeff, step, take_eq _ _ _ i.isLt]
    exact residual_sound (at_center hp) i
  have hj : ∀ z : VecN 55, (∀ i : Fin 55,
        |z i - midpoint p i| ≤ delta * ((listGetInt weights i.val : ℝ) / 1)) →
      ∀ k i : Fin 55, (pGet (listGetRowB224 cols k.val) i.val).Mem
        (fderiv ℝ chart z (Pi.single k 1) i) := by
    intro z hz k i
    have hb : closed p z := fun j => by
      have h := hz j
      rw [unit_weight,mul_one] at h
      exact h
    rw [← jac k, get_eq]
    exact column_sound (on_ball hp hb) k i
  have he : (errNum : ℝ) / (((1 : Int) : ℝ) * (U224R * U224R)) = 1/16 := by
    norm_num [errNum,U224R]
  have hm : (invNum : ℝ) / (((1 : Int) : ℝ)*U224R) * 1 = 128 := by
    norm_num [invNum,U224,U224R]
  obtain ⟨⟨P,hnorm,_,hdef⟩,δ,ψ,hδ,hψ⟩ := inverse_estimates_of_certificate
    chart (midpoint p) center mat rows cols weights 1 delta radius invNum 1 stepNum 1 errNum 1
    hcert one_pos (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [delta]) (by norm_num [radius]) (by rw [he]; norm_num)
    (by rw [he,hm]; norm_num [stepNum,U224R,delta,radius])
    (fun z _ => chart_analytic z) hc hj
  have stays : ∀ w : VecN 55, (∀ i, |w i - center i| < δ) → closed p (ψ w) := by
    intro w hw j
    have h := ((hψ w hw).1 j).le
    rw [unit_weight,mul_one] at h
    exact h
  refine ⟨ψ,δ,⟨⟨hδ,?_⟩,stays,fun w hw => (hψ w hw).2.2.2.1⟩⟩
  intro w hw
  obtain ⟨hstay,hmaps,_,_,han⟩ := hψ w hw
  refine ⟨hmaps,han,inverse_bound_of_rows (P:=P) ?_ ?_⟩
  · intro i
    have ha := hnorm i
    rw [hm,unit_weight,mul_one] at ha
    exact ha
  · intro i
    have hd := hdef (ψ w) (fun j => (hstay j).le) i
    rw [he] at hd
    simpa only [unit_weight,mul_one] using hd

#print axioms at_center
#print axioms on_ball
#print axioms inverse_branch
end
end Ch6Upper.Plane56
