import WindowCore
import LogRank.JetPositive

open LogRank LogRank.Jet
open scoped Classical
noncomputable section
namespace OrderWindow
namespace Word

variable {X Z : Type} {d : ℕ} {z : X → Z → ℝ} {x : X}

/-- A base word followed by n copies of the same block, before the truncation. -/
def tail (a : List Z) (n : ℕ) := (List.replicate n a).flatten

theorem length_tail (a : List Z) (n : ℕ) : (tail a n).length = n * a.length := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [show tail a (n+1) = a ++ tail a n by simp [tail,List.replicate_succ]]
    rw [List.length_append, ih, Nat.succ_mul, add_comm]

def key (w a : List Z) (n : ℕ) (h : w.length + n*a.length ≤ d) : Key Z d :=
  ⟨w ++ tail a n, by rw [List.length_append,length_tail]; exact h⟩

theorem value (u : Z → ℝ) (a : List Z) (n : ℕ) :
    ((tail a n).map u).prod = (a.map u).prod ^ n := by
  induction n with
  | zero => simp [tail]
  | succ n ih =>
    rw [show tail a (n+1) = a ++ tail a n by simp [tail,List.replicate_succ]]
    rw [List.map_append,List.prod_append,ih,pow_succ']

def ray (v : Key Z d → ℝ) (w a : List Z) (n : ℕ) :=
  if h : w.length + n*a.length ≤ d then v (key w a n h) else 0

def freq (z : X → Z → ℝ) (x : X) (a : List Z) (i : X) :=
  (a.map (z i - z x)).prod

/-- We ignore the anchor and all other zero frequencies only at positive orders. -/
theorem finite_modes {v : Key Z d → ℝ} (hv : v ∈ space z x) (w a : List Z)
    (s : Finset ℝ) (hs : ∀ i, freq z x a i ≠ 0 → freq z x a i ∈ s) :
    ∃ c : ℝ → ℝ, ∀ n : ℕ, 0 < n → w.length+n*a.length ≤ d →
      ray v w a n = ∑ t ∈ s, c t * t ^ n := by
  unfold space at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    let y := freq z x a i
    let b := (w.map (z i - z x)).prod
    refine ⟨fun t => if t = y then b else 0, ?_⟩
    intro n hn he
    rw [ray, dite_eq_left he]
    change ((w ++ tail a n).map (z i - z x)).prod = _
    rw [List.map_append, List.prod_append, value]
    change b * y ^ n = _
    simp_rw [ite_mul,zero_mul]
    rw [Finset.sum_ite_eq']
    by_cases h : y = 0
    · simp [h, zero_pow hn.ne']
    · rw [ite_eq_left (hs i h)]
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    intro n _ he
    simp [ray,he]
  | add v u _ _ ih ih' =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨b,hb⟩ := ih'
    refine ⟨fun t => c t + b t, ?_⟩
    intro n hn he
    simp_rw [add_mul,Finset.sum_add_distrib,← hc n hn he,← hb n hn he]
    simp [ray,he]
  | smul r v _ ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨fun t => r*c t,?_⟩
    intro n hn he
    simp_rw [mul_assoc,← Finset.mul_sum, ← hc n hn he]
    simp [ray,he]

/-- Within the legal length budget, two true anchored moments agreeing on one
    full positive block agree on every positive repetition of the same word. -/
theorem recover_ray {v u : Key Z d → ℝ} (hv : v ∈ space z x) (hu : u ∈ space z x)
    (w a : List Z) (s : Finset ℝ) (h0 : 0 ∉ s)
    (hs : ∀ i, freq z x a i ≠ 0 → freq z x a i ∈ s)
    {b : ℕ} (hb : 0 < b)
    (hlen : ∀ j < s.card, w.length+(b+j)*a.length ≤ d)
    (h : ∀ j < s.card, ray v w a (b+j) = ray u w a (b+j))
    {t : ℕ} (ht : 0 < t) (hd : w.length+t*a.length ≤ d) :
    ray v w a t = ray u w a t := by
  obtain ⟨c,hc⟩ := finite_modes hv w a s hs
  obtain ⟨e,he⟩ := finite_modes hu w a s hs
  have eq := recover s h0 c e b (fun j hj =>
    (hc (b+j) (by omega) (hlen j hj)).symm.trans
      ((h j hj).trans (he (b+j) (by omega) (hlen j hj))))
  rw [hc t ht hd,he t ht hd]
  exact Finset.sum_congr rfl fun y hy => by rw [eq y hy]

/-- Actual columns of the projection used by the log-rank proof. -/
theorem recover_F [Fintype Z] (z : X → Z → ℝ) (x : X)
    (v u : Key Z d → ℝ) (w a : List Z) (s : Finset ℝ) (h0 : 0 ∉ s)
    (hs : ∀ i, freq z x a i ≠ 0 → freq z x a i ∈ s)
    {b : ℕ} (hb : 0 < b)
    (hlen : ∀ j < s.card, w.length+(b+j)*a.length ≤ d)
    (h : ∀ j < s.card, ray ((F z x).mulVec v) w a (b+j) =
        ray ((F z x).mulVec u) w a (b+j))
    {t : ℕ} (ht : 0 < t) (hd : w.length+t*a.length ≤ d) :
    ray ((F z x).mulVec v) w a t = ray ((F z x).mulVec u) w a t :=
  recover_ray (F_mem z x v) (F_mem z x u) w a s h0 hs hb hlen h ht hd

end Word

end OrderWindow
end
