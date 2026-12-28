import SlopeRegular
import ReselectLimit

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

namespace OrderFn
variable (g : OrderFn K) {a b n i j : ℕ} {x y : K} {f h : K⟦X⟧}

def Truncated (M q : ℕ) (p : K⟦X⟧) : Prop :=
  (∀ j > q, coeff j p = 0) ∧
  ∃ (m : ℕ) (A : ℕ → K⟦X⟧), 0 < m ∧ m ≤ M ∧
    (∀ i < m, (∀ n, g.ge 0 (coeff n (A i))) ∧ g.ge 1 (coeff 0 (A i))) ∧
    ∀ i ≤ q, coeff i (p^m) = coeff i (∑ l ∈ range m, A l * p^l)

theorem short {M q : ℕ} (hf : g.Truncated M q f) (ha : 0 < a) (hb : 0 < b)
    (he : g.Face a b f i) : q < M*i := by
  by_contra! ht
  obtain ⟨_,m,A,_,hm,hr,hs⟩ := hf
  have hl : g.bound a b (∑ l ∈ range m, A l * f^l) 1 := by
    apply g.sum_bound
    intro j hj
    obtain ⟨h0,h1⟩ := hr j (mem_range.mp hj)
    have hand : g.bound a b (A j) 1 := by
      intro n hn
      rw [height]
      rcases n.eq_zero_or_pos with h|h
      · subst n
        have ht := mul_pos (Int.natCast_pos.mpr hb) (show 0 < g.ord _ from h1 hn)
        simp only [Nat.cast_zero,mul_zero,zero_add]
        exact ht
      have ht := mul_pos (Int.natCast_pos.mpr ha) (Int.natCast_pos.mpr h)
      have hu := mul_nonneg (Int.natCast_nonneg b) (h0 n hn)
      omega
    exact g.mul_bound hand (g.power_bound he.ok j)
  have hx := g.power_face he m
  have h := hl (m*i)
  rw [← hs _ ((Nat.mul_le_mul_right i hm).trans ht)] at h
  have hh := h hx.term
  rw [hx.hit] at hh
  omega

theorem earlier {M q : ℕ} (hf : g.Truncated M q f) (hi : 0 < i)
    (hp : 0 < g.poles f i) (h : ∀ j ≤ q, g.poles f j*i ≤ g.poles f i*j) :
    q < M*i := by
  let a := g.poles f i
  have hc : g.bound a i f 0 := by
    apply g.price_bound
    intro j
    rcases le_or_gt j q with hl|hl
    · exact h j hl
    simp [poles,hf.1 _ hl,pole]
  obtain ⟨he,ht⟩ := g.active (x := coeff i f) hp
  have hit : g.height a i i (coeff i f) = 0 := by
    rw [height,ht]
    change (a:ℤ)*i + (i:ℤ) * -(a:ℤ) = 0
    ring
  have hex : ∃ j, coeff j f ≠ 0 ∧ g.height a i j (coeff j f) = 0 := ⟨i,he,hit⟩
  obtain ⟨ha,hb⟩ := Nat.find_spec hex
  have ht' : Nat.find hex ≤ i := Nat.find_min' hex ⟨he,hit⟩
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left M ht')
  apply g.short hf hp hi (i := Nat.find hex)
  refine ⟨hc,ha,hb,?_⟩
  intro j hj hn
  exact lt_of_le_of_ne (hc j hn) (fun heq => Nat.find_min hex hj ⟨hn,heq.symm⟩)

end OrderFn

end PoleSequence
end
