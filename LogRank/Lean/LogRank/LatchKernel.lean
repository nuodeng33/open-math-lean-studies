module

public import LogRank.LatchMass

/-! Many independent affine functions cannot be almost zero on the
same large strip. The statement is uniform in all real coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Latch

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {A B : Finset Y} {U : Submodule ℝ (Y → ℝ)} {x : X} {g : Y → Bool}

theorem price (hr : 64 ≤ r) (hu : n ≤ r^m*s)
    (hv : r^(m+3)*s ≤ r^(m+3)*t+(r+1)*n) :
    n ≤ r^(m+1)*t := by
  have h₁ : r+1 ≤ r^2 := by nlinarith
  have h₂ : 2*r^2 ≤ r^3 := by nlinarith only [Nat.mul_le_mul_right (r^2) hr]
  have h₃ : 2*r^2*n ≤ r^(m+3)*s := by
    rw [pow_add,mul_comm (r^m),mul_assoc (r^3)]
    exact Nat.mul_le_mul h₂ hu
  have h₄ := Nat.mul_le_mul_right n h₁
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < r^2)
  rw [← mul_assoc,← pow_add,show 2+(m+1)=m+3 by omega]
  rw [mul_assoc 2] at h₃
  omega

variable [Fintype X] [Fintype Y]

theorem bound (f : X → Y → Bool) (hv : U ≤ forms f 1)
    (hz : ∀ v ∈ U, ∀ y ∈ B, v y = 0) :
    finrank ℝ U + (bitMatrix (block f univ B)).rank ≤ (bitMatrix f).rank+1 := by
  let V := forms f 1
  let p := LinearMap.funLeft ℝ ℝ (Subtype.val : ↥B → Y)
  have h := (p.domRestrict V).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict,← V.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at h
  have hi : U ≤ V ⊓ p.ker := by
    intro v he
    exact ⟨hv he,LinearMap.mem_ker.mpr (funext fun y => hz _ he y y.property)⟩
  have he : Submodule.span ℝ (Set.range (bitMatrix (block f univ B)).row) ≤ V.map p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨_,letter f x.val,rfl⟩
  rw [← finrank_span_range_row,add_comm]
  exact (Nat.add_le_add (Submodule.finrank_mono he) (Submodule.finrank_mono hi)).trans
    (h.le.trans (dimension f))

theorem tiny (hc : Stable f d a) (hr : 64 ≤ (bitMatrix f).rank)
    (hr' : (bitMatrix f).rank < 2^h) (ha : 8*(h*(m+1)) ≤ a)
    (hA : Fintype.card Y ≤ (bitMatrix f).rank^m*A.card) :
    8*finrank ℝ (loss f A ((bitMatrix f).rank^(m+3))) ≤ (bitMatrix f).rank+8 := by
  obtain ⟨B,_,hb,hb'⟩ := prune f A ((bitMatrix f).rank^(m+3))
  have ht := price hr hA hb
  have he := bound f (included f A _) hb'
  have hh := retains hc hr hr' (Nat.succ_pos m) ha (S:=univ) (T:=B)
    (by rw [card_univ,mul_left_comm (_^(m+1))];exact Nat.mul_le_mul_left _ ht)
  omega

end LogRank.Latch
