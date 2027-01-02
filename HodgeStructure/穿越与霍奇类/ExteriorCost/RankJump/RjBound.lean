import RjBlock

noncomputable section
namespace RankJump
open Submodule Module

variable {K A B : Type*} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
variable {ι σ : Type} [LinearOrder ι] [Fintype ι] [Nonempty ι] [Fintype σ]

theorem bound (q : Submodule K B) (p : Submodule K A) (z : A →ₗ[K] A →ₗ[K] B)
    [FiniteDimensional K (A ⧸ p)] {r : ℕ} (hr : finrank K (A ⧸ p) ≤ r)
    (k l : σ → ℕ) (hk : ∀ e, 2*r ≤ k e) (hl : ∀ e, 2*r ≤ l e)
    (prod : ∀ x ∈ p, ∀ y ∈ p, z x y ∈ q)
    (a b : σ → Word ι → A) (v : σ → Word ι → B)
    (mul : ∀ e i j, wt i = k e → wt j = l e → z (a e i) (b e j) = v e (i+j))
    (fill : ∀ s : Submodule K B, (∀ e x, wt x = k e+l e → v e x ∈ s) → s = ⊤) :
    finrank K (B ⧸ q) ≤ Fintype.card σ * (2*r+1)^(Fintype.card ι) := by
  classical
  let c (e : σ) := (shell ι (k e + l e) r).image (q.mkQ ∘ v e)
  let all := Finset.univ.biUnion c
  let small := span K (all : Set (B ⧸ q))
  have big : comap q.mkQ small = ⊤ := by
    apply fill
    intro e
    apply from_shell _ p z hr (hk e) (hl e) _ (a e) (b e) _ (mul e)
    · intro x hx
      apply subset_span
      exact Finset.mem_biUnion.mpr ⟨e,Finset.mem_univ _,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
    · intro x hx y hy
      change q.mkQ (z x y) ∈ small
      rw [mkQ_apply, (Submodule.Quotient.mk_eq_zero q).mpr (prod x hx y hy)]
      exact zero_mem small
  have whole : small = ⊤ := by
    rw [eq_top_iff]
    intro t _
    obtain ⟨x,rfl⟩ := q.mkQ_surjective t
    exact (show x ∈ comap q.mkQ small by rw [big]; exact mem_top)
  have size : finrank K small ≤ all.card := finrank_span_finset_le_card all
  rw [whole,finrank_top] at size
  refine size.trans (Finset.card_biUnion_le.trans ?_)
  have z' : ∑ e : σ, (c e).card ≤ ∑ _e : σ, (2*r+1)^(Fintype.card ι) :=
    Finset.sum_le_sum (fun e _ => Finset.card_image_le.trans (shell_bound _ _))
  simpa using z'

end RankJump
