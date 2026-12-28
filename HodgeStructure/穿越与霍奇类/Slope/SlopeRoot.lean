import SlopeEquation

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

namespace OrderFn

variable (g : OrderFn K) {N : ℕ} {u : Fin N → K⟦X⟧} {f : K⟦X⟧}

theorem recurrence [CharZero K] (hu : ∀ i, u i ∈ g.regular)
    (he : ∑ j, u j*euler^[j.val] f = 0) :
    ∃ w, Balance (g.poles f) w (activeShifts u) := by
  choose w hw hregular using fun i => g.threshold (pol u i) (g.pol_reg hu i)
  refine ⟨w,?_⟩
  intro l hl
  obtain ⟨m,hm⟩ := hregular l hl
  refine ⟨m,?_⟩
  intro n hn hp
  have h := coefficients u f he (n+l)
  let t := fun i : ℕ => (pol u i).eval ((n+l-i:ℕ):K) * coeff (n+l-i) f
  let cost : ℤ := (w l:ℤ) - g.poles f n
  have hlead : t l ≠ 0 ∧ g.ord (t l) = cost := by
    obtain ⟨h₁,h₂⟩ := hm n hn
    obtain ⟨h₃,h₄⟩ := g.active (x := coeff n f) hp
    unfold t
    rw [Nat.add_sub_cancel]
    exact ⟨mul_ne_zero h₁ h₃, by rw [g.mul h₁ h₃,h₂,h₄];rfl⟩
  by_contra! hu'
  have hcost (i) (hi : i ∈ range (n+l+1)) (hneq : i ≠ l) : g.ge (cost+1) (t i) := by
    intro ht
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ht
    have he' : i ∈ activeShifts u := ⟨n+l-i,h₁⟩
    have hval := hu' i he' hneq (Nat.le_of_lt_succ (mem_range.mp hi))
    have h₃ : (w i:ℤ) ≤ g.ord ((pol u i).eval ((n+l-i:ℕ):K)) := hw i _ h₁
    have h₄ : -(g.poles f (n+l-i):ℤ) ≤ g.ord (coeff (n+l-i) f) := g.floor _ h₂
    unfold t cost
    rw [g.mul h₁ h₂]
    omega
  exact (g.unique_min (f := t) (mem_range.mpr (by omega : l < n+l+1))
    hlead.1 hlead.2 hcost).1 h

/-- A power series over an equicharacteristic discretely valued
field. The conclusions use only its actual pole sequence. -/
theorem rigidity [CharZero K] (hf : g.Root f)
    (hz : g.poles f 0 = 0) (hlin : ∃ B : ℝ, ∀ n, (g.poles f n:ℝ) ≤ B*n)
    (hp : ∃ n, 0 < g.poles f n) :
    ∃ a b H l n : ℕ, 0 < a ∧ 0 < b ∧ b ≤ l ∧ 0 < H ∧
      sSup (rates (g.poles f)) = (a:ℝ)/b ∧ Line (g.poles f) a b H l n := by
  obtain ⟨N,u,hu,hs,he⟩ := g.equation hf
  obtain ⟨w,hw⟩ := g.recurrence hu he
  obtain ⟨l,_,i,_,hi,hj,hq,_,_,H,n,hH,hline⟩ :=
    rigid hz hlin hp (g.positive_never_largest hf hz) (some_active u hs) hw
  refine ⟨_,_,H,l,n,Nat.sub_pos_of_lt hj,Nat.sub_pos_of_lt hi,Nat.sub_le _ _,hH,?_,hline⟩
  rw [hq,jump,Nat.cast_sub hj.le,Nat.cast_sub hi.le]


end OrderFn

end PoleSequence
end
