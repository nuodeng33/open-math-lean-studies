module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Tactic.FieldSimp
@[expose] public section

/-! Rational upper certificates for the six real arctangents in the L=4
baseline. Candidate half angles are checked by natural-number inequalities
before using the exact tangent double-angle identity. -/
open Real
namespace MAIS.CoinLine.AngleCert

def D : ℕ := 100000000000000

def valid (u : ℕ) : List ℕ → Bool
| [] => true
| w :: xs => decide (w < D ∧ u*D^2 ≤ 2*w*D^2 + u*w^2) && valid w xs

def cap (u : ℕ) : List ℕ → ℕ
| [] => u
| w :: xs => 2 * cap w xs

theorem atan_self {x : ℝ} (hx : 0 ≤ x) : arctan x ≤ x := by
  have hm : Monotone (fun y => y - arctan y) := by
    apply monotone_of_hasDerivAt_nonneg (f' := fun y => 1 - 1 / (1 + y^2))
    · exact fun y => (hasDerivAt_id' y).sub (Real.hasDerivAt_arctan y)
    · intro y
      change (0:ℝ) ≤ 1 - 1/(1+y^2)
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      linarith [sq_nonneg y]
  simpa using hm hx

theorem bound {u : ℕ} {xs : List ℕ} (h : valid u xs = true) :
    arctan ((u:ℝ)/D) ≤ (cap u xs:ℝ)/D := by
  have hd : 0 < (D:ℝ) := by norm_num [D]
  induction xs generalizing u with
  | nil => exact atan_self (by positivity)
  | cons w xs ih =>
    simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
    have hw : (w:ℝ) < D := by exact_mod_cast h.1.1
    have h1 : (w:ℝ)/D < 1 := (div_lt_one hd).mpr hw
    have h0 : 0 ≤ (w:ℝ)/D := by positivity
    have h2 : 0 < 1 - ((w:ℝ)/D)^2 := by nlinarith only [h1,h0]
    have he : (u:ℝ)*D^2 ≤ 2*w*D^2 + (u:ℝ)*w^2 := by exact_mod_cast h.1.2
    have hc : arctan ((u:ℝ)/D) ≤ 2*arctan ((w:ℝ)/D) := by
      rw [two_mul_arctan (by linarith only [h0]) h1]
      apply arctan_le_arctan_iff.mpr
      rw [le_div_iff₀ h2]
      field_simp
      nlinarith only [he]
    rw [cap,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left (ih h.2) (by norm_num))

theorem angle_le {a b u : ℕ} {xs : List ℕ} (hb : 0 < b) (hs : a*D^2 ≤ b*u^2)
    (hv : valid u xs = true) : arctan √((a:ℝ)/b) ≤ (cap u xs:ℝ)/D := by
  apply le_trans _ (bound hv)
  apply arctan_le_arctan_iff.mpr
  have hd : 0 < (D:ℝ) := by norm_num [D]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity),mul_comm _ (b:ℝ)]
  exact_mod_cast hs

theorem angle0 :
    arctan √((32:ℝ)/4) ≤ (123095945445376:ℝ)/100000000000000 := by
  let xs : List ℕ := [70710678118655,31783724519579,15509587782961,7708711622121,3848646707828,1923611300309,961716692847,480847228303,240422224435,120210938505,60105447539,30052721056]
  have h := angle_le (a := 32) (b := 4) (u := 282842712474620) (xs := xs)
    (by decide) (by decide +kernel) (by unfold xs; decide +kernel)
  rw [show cap 282842712474620 xs = 123095945445376 by unfold xs; decide +kernel] at h
  simpa [D] using h

theorem angle1 :
    arctan √((68:ℝ)/400) ≤ (39107367882752:ℝ)/100000000000000 := by
  let xs : List ℕ := [19806764622230,9808112689805,4892318593333,2444697338537,1222166088277,611060226628,305527261285,152763274144,76381592510,38190790685,19095394647,9547697237]
  have h := angle_le (a := 68) (b := 400) (u := 41231056256177) (xs := xs)
    (by decide) (by decide +kernel) (by unfold xs; decide +kernel)
  rw [show cap 41231056256177 xs = 39107367882752 by unfold xs; decide +kernel] at h
  simpa [D] using h

theorem angle2 :
    arctan √((51:ℝ)/625) ≤ (27824682319872:ℝ)/100000000000000 := by
  let xs : List ℕ := [14002800840281,6967412238514,3479488452037,1739217974413,869543235599,434763399781,217380672668,108690207933,54345087917,27172541953,13586270726,6793135332]
  have h := angle_le (a := 51) (b := 625) (u := 28565713714172) (xs := xs)
    (by decide) (by decide +kernel) (by unfold xs; decide +kernel)
  rw [show cap 28565713714172 xs = 27824682319872 by unfold xs; decide +kernel] at h
  simpa [D] using h

theorem angle3 :
    arctan √((153:ℝ)/289) ≤ (62901480742912:ℝ)/100000000000000 := by
  let xs : List ℕ := [32530462932505,15856287977682,7878928047307,3933369124173,1965924466233,982867276205,491421770209,245709401672,122854515409,61427234527,30713614367,15356806822]
  have h := angle_le (a := 153) (b := 289) (u := 72760687510900) (xs := xs)
    (by decide) (by decide +kernel) (by unfold xs; decide +kernel)
  rw [show cap 72760687510900 xs = 62901480742912 by unfold xs; decide +kernel] at h
  simpa [D] using h

theorem angle4 :
    arctan √((9:ℝ)/25) ≤ (54041950343168:ℝ)/100000000000000 := by
  let xs : List ℕ := [27698396494844,13593295954573,6765538017165,3378906897207,1688971510929,844425539029,422205243266,211101680877,105550722845,52775346724,26387671525,13193835533]
  have h := angle_le (a := 9) (b := 25) (u := 60000000000000) (xs := xs)
    (by decide) (by decide +kernel) (by unfold xs; decide +kernel)
  rw [show cap 60000000000000 xs = 54041950343168 by unfold xs; decide +kernel] at h
  simpa [D] using h

theorem angle5 :
    arctan √((32:ℝ)/31) ≤ (79333501460480:ℝ)/100000000000000 := by
  let xs : List ℕ := [41887053578876,20097590236612,9949323070602,4962411170289,2479679938329,1239649439147,619800908811,309897478232,154948367100,77474137049,38737062712,19368530630]
  have h := angle_le (a := 32) (b := 31) (u := 101600101600153) (xs := xs)
    (by decide) (by decide +kernel) (by unfold xs; decide +kernel)
  rw [show cap 101600101600153 xs = 79333501460480 by unfold xs; decide +kernel] at h
  simpa [D] using h

#print axioms angle0
#print axioms angle5
end MAIS.CoinLine.AngleCert
