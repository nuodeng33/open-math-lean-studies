import O92Mixed
import Mathlib.Tactic

/-! # MAIS-O92: one active gate inside the physical mean cross-entropy
The full loss below is written with logits shifted by the target logit,
a constant offset which cancels exactly. -/
open Set Filter Topology Real

namespace O92.Death
noncomputable section

variable {G : Type*} [Fintype G] [AddGroup G]

def co (i : Fin 3) (a : G) : Param G →L[ℝ] ℝ := EuclideanSpace.proj (i,a)

omit [AddGroup G] in
@[simp] theorem co_apply (i : Fin 3) (a : G) (p : Param G) : co i a p = p (i,a) := rfl

def inp (a b : G) : Param G →L[ℝ] ℝ := co 0 a + co 1 b
def s : Param G →L[ℝ] ℝ := inp 0 0
def g (j : G) : Param G →L[ℝ] ℝ := co 2 j - co 2 0
def time (G : Type*) [Fintype G] : ℝ := (Fintype.card G : ℝ)^2
theorem time_pos (G : Type*) [Fintype G] [Nonempty G] : 0 < time G := by
  unfold time
  positivity

def start (p : Param G) := ∃ a b, 0 < inp a b p
def dead (p : Param G) := ∀ a b, inp a b p ≤ 0
def Safe (p : Param G) :=
  (∀ a b, (a,b) ≠ ((0,0) : G × G) → inp a b p < 0) ∧ ∀ j, j ≠ 0 → 1 < g j p

def Base (G : Type*) [Fintype G] := log (Fintype.card G : ℝ)
def relu (p : Param G) (a b : G) := max (inp a b p) 0
def score (p : Param G) (a b c : G) := exp (relu p a b * (p (2,c) - p (2,a+b)))
def prob (p : Param G) (a b c : G) :=
  exp (relu p a b * p (2,c)) / ∑ j, exp (relu p a b * p (2,j))
def offset (p : Param G) (a b : G) := log (∑ j, score p a b j) - Base G
def full (p : Param G) := Base G + (∑ a, ∑ b, offset p a b) / time G

theorem cross_entropy (p : Param G) :
    full p = (∑ a, ∑ b, -log (prob p a b (a+b))) / (Fintype.card G : ℝ)^2 := by
  have eq (a b : G) : -log (prob p a b (a+b)) = offset p a b + Base G := by
    have h : ∑ j, score p a b j =
        (∑ j, exp (relu p a b * p (2,j))) / exp (relu p a b * p (2,a+b)) := by
      simp only [score,mul_sub,exp_sub,Finset.sum_div]
    rw [prob, ← log_inv, inv_div, offset, sub_add_cancel, h]
  simp only [eq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    full,time]
  have hn : (Fintype.card G : ℝ) ≠ 0 := by positivity
  field_simp
  ring

def weight (p : Param G) (j : G) := exp (s p * g j p)
def Z (p : Param G) := ∑ j, weight p j
def active (p : Param G) := Base G + (log (Z p) - Base G) / time G

theorem Z_pos (p : Param G) : 0 < Z p :=
  Finset.sum_pos (fun _ _ => exp_pos _) Finset.univ_nonempty

private theorem smooth_weight (j : G) : ContDiff ℝ 2 (fun p => weight p j) := by
  have hs : ContDiff ℝ 2 (s (G:=G)) := (s (G:=G)).contDiff
  exact (hs.mul (g j).contDiff).exp

theorem smooth_active : ContDiff ℝ 2 (active (G:=G)) := by
  have hZ : ContDiff ℝ 2 (Z (G:=G)) :=
    ContDiff.sum fun j _ => smooth_weight j
  exact contDiff_const.add (((hZ.log fun p => (Z_pos p).ne').sub contDiff_const).div_const _)

theorem near_safe {p : Param G} (h : Safe p) : ∀ᶠ y in 𝓝 p, Safe y := by
  have h₁ : ∀ᶠ y in 𝓝 p, ∀ a b, (a,b) ≠ ((0,0) : G × G) → inp a b y < 0 := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
    by_cases h' : (a,b) = ((0,0): G × G)
    · simp [h']
    · exact (((inp a b).continuous.continuousAt).eventually (gt_mem_nhds (h.1 a b h'))).mono
        fun _ hlt _ => hlt
  refine h₁.and (eventually_all.mpr fun j => ?_)
  by_cases h' : j = 0
  · simp [h']
  · exact (((g j).continuous.continuousAt).eventually (lt_mem_nhds (h.2 j h'))).mono
      fun _ hlt _ => hlt

theorem off_eq {p : Param G} {a b : G} (h : inp a b p ≤ 0) : offset p a b = 0 := by
  simp [offset,score,relu,max_eq_right h,Base]

theorem single_gate {p : Param G} (h : Safe p) :
    full p = Base G + offset p 0 0 / time G := by
  classical
  have h1 : ∑ a, ∑ b, offset p a b = offset p 0 0 := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
    · exact Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)
        (fun b _ hb => off_eq (h.1 _ _ (by simp [hb])).le)
    · exact fun a _ ha => Finset.sum_eq_zero fun b _ => off_eq (h.1 _ _ (by simp [ha])).le
  rw [full,h1]

theorem pos_gate {p : Param G} (h : Safe p) (hs : 0 ≤ s p) : full p = active p := by
  rw [single_gate h]
  change 0 ≤ inp 0 0 p at hs
  simp only [active,offset,Z,weight,score,relu,max_eq_left hs,g,s,ContinuousLinearMap.sub_apply,co_apply]
  rw [show ((0 : G) + (0 : G)) = (0:G) from zero_add 0]

theorem neg_gate {p : Param G} (h : Safe p) (hs : s p ≤ 0) : full p = Base G := by
  rw [single_gate h, off_eq hs, zero_div, add_zero]

theorem clamp {p : Param G} (h : Safe p) : full p = max (active p) (Base G) := by
  have hg (j : G) : 0 ≤ g j p := by
    by_cases hj : j = 0
    · simp [hj,g]
    · exact zero_le_one.trans (h.2 j hj).le
  have hn : 0 < (Fintype.card G : ℝ) := by positivity
  rcases le_total 0 (s p) with hs|hs
  · rw [pos_gate h hs, max_eq_left]
    have hz : (Fintype.card G : ℝ) ≤ Z p := by
      simpa using Finset.sum_le_sum (s:=Finset.univ)
        (fun j _ => (one_le_exp_iff.mpr (mul_nonneg hs (hg j))))
    exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr (log_le_log hn hz)) (time_pos G).le)
  · rw [neg_gate h hs, max_eq_right]
    have hz : Z p ≤ (Fintype.card G : ℝ) := by
      simpa using Finset.sum_le_sum (s:=Finset.univ)
        (fun j _ => exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hs (hg j)))
    exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (log_le_log (Z_pos p) hz)) (time_pos G).le)

end
end O92.Death
