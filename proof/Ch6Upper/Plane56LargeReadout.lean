module
public import Hist56.RegisterPrefix
public import Ch6Upper.Plane56HeadRows

@[expose] public section

/-! Put the quartic line into the actual centered degree-56 chart.
The high block has entries 5 through 54. Entry 50 of the base supplies
the cubic. Only the three lowest freely readable coefficients are zero. -/
namespace Ch6Upper.Plane56.QuarticLine
open Polynomial JetWords.LowPlane Ch6Upper.BoxInverse
open MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

def sectionRows (x : Base) (a : ℝ) : VecN 55 := fun i =>
  if h : 5 ≤ i.val then x ⟨i.val-5,by omega⟩ else
  if i.val = 4 then a else if i.val = 3 then x 50 else 0

def sectionPoly (x : Base) (a : ℝ) := rowsPoly (sectionRows x a)

theorem centered (x : Base) (a : ℝ) : Centered (sectionPoly x a) :=
  head_rows _

theorem quartic (x : Base) (a : ℝ) : (sectionPoly x a).coeff 4 = a :=
  low_rows (sectionRows x a) 4

theorem high_read (x : Base) (a : ℝ) (j : ℕ) (lo : 5 ≤ j) (hi : j ≤ 54) :
    (sectionPoly x a).coeff j = x ⟨j-5,by omega⟩ := by
  have h := low_rows (sectionRows x a) ⟨j,by omega⟩
  simpa only [sectionPoly,sectionRows,dite_eq_left lo] using h

theorem base_read (x : Base) (a : ℝ) : projectBase (sectionPoly x a) = x := by
  apply PiLp.ext
  intro i
  change (if i.val = 50 then (sectionPoly x a).coeff 3 else
    (sectionPoly x a).coeff (i.val+5)) = x i
  split_ifs with h
  · have e : i = 50 := Fin.ext h
    rw [e]
    exact low_rows (sectionRows x a) 3
  · rw [high_read _ _ _ (by omega) (by omega)]
    exact congrArg (fun j : Fin 51 => x j) (Fin.ext (Nat.add_sub_cancel i.val 5))

theorem projection (x : Base) (a : ℝ) :
    project (sectionPoly x a) = pair x a := by
  rw [project,base_read,quartic]

def cutoff (M : ℝ) : ℝ := (64*(1+2^100*M))^52

theorem large_quartic {M : ℝ} (hm : 0 ≤ M) (x : Base) (hx : ∀ i, |x i| ≤ M)
    (a : ℝ) (ha : cutoff M < |a|) :
    0 < lowSize (sectionPoly x a) ∧
    ∀ j : ℕ, 6 ≤ j → j ≤ 54 →
      |(sectionPoly x a).coeff j| ≤ (1/2^100)*(lowSize (sectionPoly x a)/64)^(56-j) := by
  let p := sectionPoly x a
  have rb : 64*(1+2^100*M) < powerRoot (p.coeff 4) 52 := by
    by_contra! le
    have g := pow_le_pow_left₀ (show 0 ≤ powerRoot (p.coeff 4) 52 from
      Real.rpow_nonneg (abs_nonneg _) _) le 52
    rw [root_power _ _ (by decide),show p.coeff 4 = a from quartic x a] at g
    exact ha.not_ge g
  have le : 64*(1+2^100*M) < lowSize p :=
    rb.trans_le ((le_max_left _ _).trans (le_max_right _ _))
  have hpos : 0 ≤ 2^100*M := by positivity
  have large : 1+2^100*M ≤ lowSize p/64 := by linarith
  refine ⟨show 0 < lowSize p by linarith,?_⟩
  intro j hj hd
  have high : |(sectionPoly x a).coeff j| ≤ M := by
    rw [high_read _ _ _ (by omega) hd]
    exact hx _
  have hn : 1 ≤ lowSize p/64 := by linarith
  have hpow := le_self_pow₀ hn (show 56-j ≠ 0 by omega)
  refine high.trans ?_
  change M ≤ (1/2^100)*(lowSize p/64)^(56-j)
  rw [one_div, ← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  linarith

#print axioms centered
#print axioms projection
#print axioms large_quartic
end
end Ch6Upper.Plane56.QuarticLine
