import RankCompetition.TR05.Order
import RankCompetition.TR05.Regular

/-! An arbitrarily small displacement of the ordinary amplitudes separates
the finitely many labels. No positivity or ordering is imposed on a witness. -/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

namespace Pair
variable {p : Entry n} {a b : Fin r}

theorem clip_injective : Function.Injective clip := by
  intro x y he
  unfold clip at he
  have h := (div_eq_div_iff (by positivity) (by positivity)).mp he
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hx,abs_of_nonneg hy] at h;linarith
  · exact le_antisymm (by nlinarith [abs_nonneg y,abs_nonneg x])
      (hy.trans hx)
  · exact le_antisymm (hx.trans hy) (by nlinarith [abs_nonneg x,abs_nonneg y])
  · rw [abs_of_nonpos hx,abs_of_nonpos hy] at h;linarith

theorem clip_off (x : ℝ) : clip x ≠ 1 ∧ clip x ≠ -1 := by
  unfold clip
  have hp : 0 < 1 + |x| := by positivity
  exact ⟨(show x/(1+|x|) < 1 from (div_lt_iff₀ hp).mpr (by linarith [le_abs_self x])).ne,
    (show -1 < x/(1+|x|) from (lt_div_iff₀ hp).mpr (by linarith [neg_le_abs x])).ne'⟩

theorem tagged_of_separate {x : Space p r} (ht : x (time p a) = 0)
    (hne : ∀ i, i ≠ a → i ≠ b → x (time p i) ≠ 0)
    (hsep : ∀ i k, i ≠ a → i ≠ b → k ≠ a → k ≠ b →
      x (time p i) = x (time p k) → i=k) :
    Tagged a b x := by
  have he (k) : label a b x k =
      if k=a then 1 else if k=b then -1 else clip (x (time p k)) := by
    simp [label,ht]
  constructor
  · intro i k h
    rw [he,he] at h
    have hi := clip_off (x (time p i))
    have hk := clip_off (x (time p k))
    have hh : clip (x (time p i)) = clip (x (time p k)) →
        x (time p i) = x (time p k) := fun e => clip_injective e
    split_ifs at h <;> grind
  · intro k
    rw [he];split_ifs
    · norm_num
    · norm_num
    · exact div_ne_zero (hne k (by assumption) (by assumption)) (by positivity)

def perturb (p : Entry n) (a : Fin r) : Space p r :=
  WithLp.toLp 2 fun z => if z.1=a then 0 else (z.1.val:ℝ)+1

theorem transversal_tagging {x : Space p r}
    (ht : x (time p a) = 0) (hi : Transverse a b x) :
    ∃ y : Space p r, y (time p a) = 0 ∧ Tagged a b y ∧ Transverse a b y := by
  let y (t : ℝ) := x + t • perturb p a
  have hy : Tendsto y (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous y := by unfold y;fun_prop
    simpa [y] using h.continuousAt (x:=0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hz (t) : y t (time p a) = 0 := by
    have ha : x ⟨a,none⟩ = 0 := ht
    simp [y,perturb,time,ha]
  have he (i) (h : i ≠ a) (t) :
      y t (time p i) = x (time p i)+t*((i.val:ℝ)+1) := by simp [y,perturb,time,h]
  have hne : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i, i ≠ a → i ≠ b → y t (time p i) ≠ 0 := by
    apply eventually_all.mpr
    intro i
    by_cases h : i=a
    · exact Eventually.of_forall fun _ e => (e h).elim
    by_cases e : x (time p i) = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht' _ _
      have hp : 0 < t := ht'
      rw [he i h,e,zero_add]
      positivity
    have hc : ContinuousAt (fun z : Space p r => z (time p i)) x :=
      (PiLp.continuous_apply 2 _ _).continuousAt
    filter_upwards [hy.eventually (hc.eventually_ne e)] with _ hn _ _
    exact hn
  have hs : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i k, i ≠ a → i ≠ b → k ≠ a → k ≠ b →
      y t (time p i) = y t (time p k) → i=k := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro k
    by_cases e : x (time p i) = x (time p k)
    · filter_upwards [self_mem_nhdsWithin] with t ht' h₁ _ h₂ _ h'
      have hp : 0 < t := ht'
      rw [he i h₁,he k h₂,e] at h'
      have hval := add_right_cancel (mul_left_cancel₀ hp.ne' (add_left_cancel h'))
      exact Fin.ext (by exact_mod_cast hval)
    have hc : ContinuousAt (fun z : Space p r => z (time p i) - z (time p k)) x :=
      (PiLp.continuous_apply 2 _ (time p i)).continuousAt.sub
        (PiLp.continuous_apply 2 _ (time p k)).continuousAt
    filter_upwards [hy.eventually (hc.eventually_ne (sub_ne_zero.mpr e))] with _ hn _ _ _ _ h'
    exact (hn (sub_eq_zero.mpr h')).elim
  obtain ⟨t,ht',hne',hs'⟩ := ((hy.eventually (injective_near (smooth_total a b) hi)).and
    (hne.and hs)).exists
  exact ⟨y t,hz t,tagged_of_separate (hz t) hne' hs',ht'⟩

end Pair
end RankCompetition.TR05
