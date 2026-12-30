import KSFinalMsChain
import Mathlib.GroupTheory.Perm.Sign

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

omit [Fintype I] [DecidableEq I] in
theorem alternate_inj (x : Tensors I n) (hx : topAlternating x) (t : Index I n)
    (h : x t≠0) : Function.Injective t := by
  intro p q he
  by_contra hp
  have ht : t ∘ Equiv.swap p q=t := by
    funext r
    by_cases h1 : r=p
    · subst r;simp [he]
    by_cases h2 : r=q
    · subst r;simp [he]
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hh := hx p q hp t
  rw [ht] at hh
  exact h (by linarith)

omit [Fintype I] [DecidableEq I] in
theorem propagate_value (x y : Tensors I n) (hx : topAlternating x) (hy : topAlternating y)
    (c : ℚ) (t : Index I n) (ht : y t=c*x t) (π : Equiv.Perm (Fin n)) :
    y (t ∘ π)=c*x (t ∘ π) := by
  refine Equiv.Perm.swap_induction_on' π ht ?_
  intro f i j hi ih
  change y ((t ∘ f) ∘ Equiv.swap i j)=c*x ((t ∘ f) ∘ Equiv.swap i j)
  rw [hy i j hi,hx i j hi,ih,mul_neg]

omit [DecidableEq I] in
theorem one_line (x : Tensors I n) (hn : n=Fintype.card I) (h : x≠0)
    (hx : topAlternating x) (y : Tensors I n) (hy : topAlternating y) :
    ∃ c : ℚ, y=c • x := by
  obtain ⟨t,ht⟩ := not_forall.mp (show ¬∀ t, x t=0 from fun he => h (funext he))
  have he : Fintype.card (Fin n)=Fintype.card I := by rw [Fintype.card_fin,hn]
  let a := Equiv.ofBijective t ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨alternate_inj x hx _ ht,he⟩)
  refine ⟨y t / x t,?_⟩
  funext s
  change y s = (y t / x t)*x s
  by_cases hs : Function.Injective s
  · let b := Equiv.ofBijective s ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hs,he⟩)
    let π := b.trans a.symm
    have hm : t ∘ π=s := by
      funext r
      exact a.apply_symm_apply (b r)
    have hv := propagate_value x y hx hy (y t / x t) t (div_mul_cancel₀ (y t) ht).symm π
    rwa [hm] at hv
  have h1 : x s=0 := Classical.byContradiction fun hv => hs (alternate_inj x hx _ hv)
  have h2 : y s=0 := Classical.byContradiction fun hv => hs (alternate_inj y hy _ hv)
  rw [h1,h2,mul_zero]

def reductions (u : I→ℚ) (R : ∀ n, Submodule ℚ (Tensors I n)) :=
  ∀ n (π : Equiv.Perm (Fin (n+2))) (x : Tensors I (n+2)), x∈R (n+2) →
    first u (relabel π x)∈R n

omit [DecidableEq I] in
theorem line_closed (u : I→ℚ) (R : ∀ n, Submodule ℚ (Tensors I n)) (hr : reductions u R)
    (r : ℕ) (x : Tensors I (Fintype.card I+2*r))
    (hx : x∈R (Fintype.card I+2*r)) (h : reaches u (Fintype.card I) r x)
    (y : Tensors I (Fintype.card I)) (hy : topAlternating y) :
    y∈R (Fintype.card I) := by
  induction r with
  | zero =>
    rw [reaches] at h
    obtain ⟨c,rfl⟩ := one_line x rfl h.1 h.2 y hy
    exact (R _).smul_mem c hx
  | succ r ih =>
    rw [reaches] at h
    obtain ⟨π,hp⟩ := h.1
    exact ih _ (hr _ π x hx) (h.2 π hp)

/-- Any rational family closed under permutations and contractions
    which contains one nonzero SO invariant in odd degree contains
    every top alternating array. The diagonal need not be normalized. -/
theorem recover_line (u : I→ℚ) (hu : ∀ i, u i≠0)
    (R : ∀ n, Submodule ℚ (Tensors I n)) (hr : reductions u R)
    (hn : Fintype.card I%2=1) (r : ℕ)
    (x : Tensors I (Fintype.card I+2*r)) (hx : x∈R (Fintype.card I+2*r))
    (h : fixed u x) (hz : x≠0)
    (y : Tensors I (Fintype.card I)) (hy : topAlternating y) :
    y∈R (Fintype.card I) :=
  line_closed u R hr r x hx (all_lengths u hu hn r x h hz) y hy

end Mass
end
end KSFinal
