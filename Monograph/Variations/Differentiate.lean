module

public import Variations.ChooseGate

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule ReverseBounds

variable {K : Type} [Field K] [CharZero K] {A B : Finset ℕ} {x : ℕ → K[X]}
  {n k i M r b N : ℕ} {W X : Space K} {Γ : ℕ → Finset K} {P : Route K}
  {p q : K[X]} {d : Diff K}

def Stable (d : Diff K) (V : Space K) := ∀ p ∈ V, vary d p ∈ V

namespace Stable

variable {V U : Space K}

lemma span_of_fixed {S : Set K[X]} (h : ∀ x ∈ S, vary d x = 0) : Stable d (span K S) := by
  intro p hp
  induction hp using Submodule.span_induction with
  | mem x hx => rw [h x hx];exact Submodule.zero_mem _
  | zero => simp [vary]
  | add x y _ _ left right => rw [vary_add]; exact Submodule.add_mem _ left right
  | smul c x hx ih =>
    rw [vary_smul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ih) (Submodule.smul_mem _ _ hx)

lemma mul (hv : Stable d V) (hu : Stable d U) : Stable d (V*U) := by
  intro p hp
  refine Submodule.mul_induction_on (C := fun z => vary d z ∈ V*U) hp ?_ ?_
  · intro a ha b hb
    rw [vary_mul]
    exact Submodule.add_mem _ (mul_mem_mul ha (hu _ hb)) (mul_mem_mul_rev (hv _ ha) hb)
  intro x y left right
  rw [vary_add]
  exact Submodule.add_mem _ left right

lemma sup (hv : Stable d V) (hu : Stable d U) : Stable d (V ⊔ U) := by
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hp
  rw [vary_add]
  exact Submodule.mem_sup.mpr ⟨_,hv _ hx,_,hu _ hy,rfl⟩

lemma window (d : Diff K) (r : ℕ) : Stable d (low K r) :=
  fun _ hp => mem_low.mpr ((degree_vary ..).trans (mem_low.mp hp))

end Stable

namespace Route

lemma Selected.derivative (s : P.Selected X W n k N M r A x Γ)
    (sub : B ⊆ A) {S : Directions K}
    (fix : ∀ d ∈ S, ∀ j ∈ B, ∀ a ∈ Γ j, d a = 0)
    (iA : i ∈ A) (curr : ∀ d ∈ S, ∀ a ∈ Γ i, d a = 0)
    (hq : q ∈ low K r) (eq : x i*q ∈ collect x (prior B i)*low K r ⊔ low K (M+r))
    (hp : p ∈ P.second S i) :
    (q*P.f i)*p ∈ collect x (Insert.insert i B)*low K r ⊔ low K (M+r) := by
  obtain ⟨d,⟨hd,hf⟩,rfl⟩ := hp
  have hd' : d ∈ P.freeze ⊤ i := P.freeze_mono le_top i hd
  have hs : d ∈ S := P.freeze_subset S i hd
  have fixed : Stable d (collect x (prior B i)) := by
    apply Stable.span_of_fixed
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨jb,lt⟩ := Finset.mem_filter.mp hj
    rw [(s.rows j (sub jb)).vary d (P.freeze_le ⊤ lt.le hd') (fix d hs j jb)]
    exact P.product_fixed hd' lt
  have hit := ((fixed.mul (Stable.window d r)).sup (Stable.window d (M+r))) _ eq
  have incl := multiply_left (V := low K r) (collect_subset x (show prior B i ⊆ Insert.insert i B
    from (Finset.filter_subset ..).trans (Finset.subset_insert ..)))
  have inc := sup_le_sup_right incl (low K (M+r))
  have he := inc hit
  have cancellation := mul_mem_mul (at_mem x (Finset.mem_insert_self i B)) (Stable.window d r q hq)
  have goal := Submodule.sub_mem _ he (Submodule.mem_sup_left cancellation)
  rw [vary_mul,add_sub_cancel_left,(s.rows i iA).vary d hd' (curr d hs),product,vary_mul,
    show vary d (P.f i) = 0 from hf,mul_zero,add_zero,←mul_assoc] at goal
  exact goal

end Route

end
end MultiplicationBudget.Variations
