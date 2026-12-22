module

public import ShiftProfiles.Anchored

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

open Module Submodule ReverseBounds
open Variations.Route

variable {K : Type} [Field K] [CharZero K] {P : Route K} {r n t i h : ℕ}
  {A J : Finset ℕ} {W : Space K} {x : ℕ → K[X]} {Γ : ℕ → Finset K} {q p : K[X]}

lemma response (rows : Rows P W t J x Γ) (sel : Anchors h h x (pool J t) A)
    {S : Directions K} (fix : ∀ d ∈ S, ∀ j ∈ A, ∀ a ∈ Γ j, d a = 0)
    (mem : i ∈ pool J t)
    (hq : q ∈ low K h) (eq : x i*q ∈ collect x (prior A i)*low K h ⊔ low K h)
    (hp : p ∈ P.second (Route.restrict S (Γ i)) i) :
    (q*P.f i)*p ∈ shift W h ⊔ low K h := by
  obtain ⟨d,⟨hd,hf⟩,rfl⟩ := hp
  have top : d ∈ P.freeze ⊤ i := P.freeze_mono le_top i hd
  obtain ⟨hs,kills⟩ := restrict_mem.mp (P.freeze_subset _ i hd)
  have fixed : Stable d (collect x (prior A i)) := by
    apply Stable.span_of_fixed
    rintro _ ⟨j,hj,rfl⟩
    obtain ⟨ja,lt⟩ := Finset.mem_filter.mp hj
    rw [rows.varies j (sel.sub ja) d (P.freeze_le ⊤ lt.le top) (fix d hs j ja)]
    exact P.product_fixed top lt
  have hit := ((fixed.mul (Stable.window d h)).sup (Stable.window d h)) _ eq
  have incl := multiply_left (V := low K h) (rows.contains ((Finset.filter_subset (fun j => j < i) A).trans sel.sub))
  have he := (sup_le_sup_right incl (low K h)) hit
  have cancellation := mul_mem_mul (rows.mem i mem) (Stable.window d h q hq)
  have goal := Submodule.sub_mem _ he (Submodule.mem_sup_left cancellation)
  rw [vary_mul,add_sub_cancel_left,rows.varies i mem d top kills,product,vary_mul,
    show vary d (P.f i) = 0 from hf,mul_zero,add_zero,←mul_assoc] at goal
  exact goal

lemma first_low (P : Route K) (i : ℕ) (S : Directions K) :
    P.first S i ≤ low K (P.a i) := by
  rintro _ ⟨d,_,rfl⟩
  exact mem_low.mpr (degree_vary d (P.f i))

omit [CharZero K] in
lemma nonvanishing {b : ℕ} (valid : P.Valid b n) (hi : i < n) : P.f i ≠ 0 := by
  intro he
  apply (valid.gate _ hi).fresh
  rw [product,he,zero_mul]
  exact Submodule.zero_mem _

end
end MultiplicationBudget.ShiftProfiles
