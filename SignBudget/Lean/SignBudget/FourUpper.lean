module

public import SignBudget.FourCircuit
public import SignBudget.FourLower
public import SignBudget.Composition

@[expose] public section

set_option autoImplicit false

open Set Polynomial Filter Topology
open scoped Polynomial
noncomputable section
namespace SignBudget

namespace Four

def tail (x : ℝ) := 231*x^6 + 1617*x^5 + 4830*x^4 + 7938*x^3 +
    7651*x^2 + 4165*x + 1024

theorem seventh_factor (x : ℝ) :
    1024 - seventh x = (1-x)^7 * tail x := by
  unfold seventh tail
  ring

theorem tail_bounds {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    0 ≤ tail x ∧ tail x ≤ 27456 := by
  obtain ⟨h,h'⟩ := hx
  unfold tail
  constructor
  · positivity
  · have he (j : ℕ) : x^j ≤ 1 := pow_le_one₀ h h'
    linarith [he 6,he 5,he 4,he 3,he 2]

private theorem both_bounds {x t : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (ht : 2 ≤ t) :
    let z := (231/t)*(1+x)^7*(2-x^2)
    |z - tail x| ≤ 65536 ∧ |z + tail x| ≤ 65536 := by
  have ⟨h₁,h₂⟩ := tail_bounds hx
  have h₃ := pow_le_one₀ (n := 2) hx.1 hx.2
  obtain ⟨h,h'⟩ := hx
  have h₄ : 231/t ≤ 116 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h₅ : (1+x)^7 ≤ 128 := calc
    _ ≤ (2:ℝ)^7 := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = _ := by norm_num
  have hl : 0 ≤ (231/t)*(1+x)^7*(2-x^2) := by
    have : 0 < t := by linarith
    have : 0 ≤ 2-x^2 := by linarith
    positivity
  have hu : (231/t)*(1+x)^7*(2-x^2) ≤ 116*128*2 :=
    mul_le_mul (mul_le_mul h₄ h₅ (by positivity) (by norm_num))
      (by linarith [sq_nonneg x]) (by linarith) (by norm_num)
  dsimp only
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem estimate {t k v : ℝ} (ht : t^2 = 1079/154) (ht0 : 2 ≤ t)
    (hk : equation k = 0) (hk0 : 0 < k) (hv : v^2 = k)
    {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    Fits (block t k v) δ (64*(1-δ)^7) := by
  have h : 0 ≤ 1-δ := sub_nonneg.mpr h1
  refine ⟨by positivity, ?_⟩
  intro x hx
  have hx0 : x ∈ Icc (0:ℝ) 1 := ⟨hδ.trans hx.1,hx.2⟩
  have ht' : 0 < t := by linarith
  let z := (231/t)*(1+x)^7*(2-x^2)
  have he (a : ℝ) (ha : |a| ≤ 65536) : |(1-x)^7*a/1024| ≤ 64*(1-δ)^7 := by
    have hy := sub_nonneg.mpr hx.2
    rw [abs_div,abs_mul,abs_pow,abs_of_nonneg hy,abs_of_pos (by norm_num : (0:ℝ) < 1024)]
    have hq := mul_le_mul (pow_le_pow_left₀ hy (sub_le_sub_left hx.1 1) 7) ha
      (abs_nonneg _) (by positivity)
    linarith
  obtain ⟨hm,hp⟩ := both_bounds hx0 ht0
  have hneg : seventh (-x) = -seventh x := by unfold seventh; ring
  rw [block_eval ht ht' hk hk0 hv,block_eval ht ht' hk hk0 hv,hneg]
  rw [show seventh x = 1024 - (1-x)^7*tail x by linarith [seventh_factor x]]
  constructor
  · convert he (z-tail x) hm using 2
    unfold z
    ring
  · convert he (z+tail x) hp using 2
    unfold z
    ring

/-- A single four-product polynomial works for every gap. -/
theorem upper_witness : ∃ p, Feasible 4 p ∧
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → Fits p δ (64*(1-δ)^7) := by
  obtain ⟨k,hk,he⟩ := choose_k
  let t := Real.sqrt (1079/154)
  have ht : t^2 = 1079/154 := Real.sq_sqrt (by norm_num)
  have ht' : 2 ≤ t := by
    have h : 0 ≤ t := Real.sqrt_nonneg _
    nlinarith
  exact ⟨_,block_feasible t k (Real.sqrt k),
    fun _ hδ h1 => estimate ht ht' he hk (Real.sq_sqrt hk.le) hδ h1⟩

theorem upper {δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1) : E 4 δ ≤ 64*(1-δ)^7 := by
  obtain ⟨p,hp,he⟩ := upper_witness
  exact E_le hp (he δ hδ h1)

/-- The four-product error has exact order seven, with constants
independent of the gap and with an infimum over all programs. -/
theorem matching : ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ < 1 →
    c*(1-δ)^7 ≤ E 4 δ ∧ E 4 δ ≤ 64*(1-δ)^7 := by
  obtain ⟨c,hc,h⟩ := lower
  exact ⟨c,hc,fun δ hδ h1 => ⟨h δ hδ h1,upper hδ.le h1.le⟩⟩

end Four
end SignBudget
