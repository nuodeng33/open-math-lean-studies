import SweepPfFiltration

noncomputable section
namespace SweepPf

variable {K T E : Type*} [Field K] [AddCommGroup E] [Module K E]
  {k : ℕ} (U : Submodule K E) (Q : E →ₗ[K] E →ₗ[K] K)

theorem extract_one (d : ℕ) {f : Perms k → K}
    (hf : f ∈ Submodule.span K (contributions U Q k d))
    (hn : ∑ σ, f σ ≠ 0) :
    ∃ (v : Slot k → E) (s : Finset (Slot k)), (∀ i ∈ s, v i ∈ U) ∧
      sᶜ.card ≤ d ∧ LinearIndependent K v ∧ ∑ σ, signed Q v σ ≠ 0 := by
  by_contra hb
  apply hn
  clear hn
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,s,hv,hs,rfl⟩ := hx
    by_contra h
    have hi : LinearIndependent K v := by
      by_contra hi
      exact h ((signed_sum Q v).trans (AlternatingMap.map_linearDependent _ v hi))
    exact hb ⟨v, s, hv, hs, hi, h⟩
  | zero => simp
  | add x y _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | smul c x _ hx => simp [← Finset.mul_sum, hx]

variable [CharZero K] [Module.Finite K U]
  (degree : T → ℕ) (B : Submodule K (T → K)) (y : T → K)
  (c : Perms k → T → K)

theorem attained
    (hcoeff : ∀ x, (fun σ => c σ x) ∈
      Submodule.span K (contributions U Q k (degree x)))
    (hc : ∀ σ, c σ - y ∈ B)
    (htop : ∀ x, degree x ≤ k)
    (heq : Module.finrank K U = k) (hn : y ∉ B) :
    ∃ (x : T) (v : Slot k → E) (s : Finset (Slot k)),
      degree x = k ∧ s.card = k ∧ (∀ i ∈ s, v i ∈ U) ∧
      LinearIndependent K v ∧ ∑ σ, signed Q v σ ≠ 0 := by
  have hav : average c ≠ 0 := by
    intro hz
    exact hn (by simpa [hz] using mean_power B y c hc)
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hav
  have hs : ∑ σ, c σ x ≠ 0 := by
    intro hz
    exact hx (by simp [average, Finset.sum_apply, hz])
  obtain ⟨v,s,hv,hcs,hi,hv'⟩ := extract_one U Q (degree x) (hcoeff x) hs
  have hc1 := flagged_bound U v s hv hi
  have hc2 := htop x
  have hc3 : s.card + sᶜ.card = k * 2 := by
    simp [Slot]
  exact ⟨x,v,s,by omega,by omega,hv,hi,hv'⟩

end SweepPf
