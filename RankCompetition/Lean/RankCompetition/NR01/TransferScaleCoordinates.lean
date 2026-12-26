module

public import RankCompetition.NR01.TransferScaleClosure

/-! Every product identified by support closure lies in the
real cyclotomic field. Its value at each primitive power can
be computed using exactly the same support operations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real Polynomial
open scoped Classical

namespace RankCompetition.NR01.Transfer

namespace OddPower
open RankCompetition.NR01.Odd

variable {n k : ℕ} {a b : ℝ}

lemma Rel.nonzero (h : Rel n k a b) (hn : 0 < n) (hk : Nat.Coprime k n)
    (ha : a ≠ 0) : b ≠ 0 := by
  obtain ⟨P,Q,h₁,h₂,h₃⟩ := h
  have hζ : IsPrimitiveRoot (generator n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  intro hb
  rw [hb,Complex.ofReal_zero,zero_mul] at h₂
  obtain ⟨R,hR⟩ := minpoly.isIntegrallyClosed_dvd ((hζ.pow_of_coprime k hk).isIntegral hn) h₂
  rw [hR,← hζ.minpoly_eq_pow_coprime hk,map_mul,minpoly.aeval,zero_mul] at h₁
  exact h₃ (primitive_relation_pow hn hζ hk Q
    ((mul_eq_zero.mp h₁.symm).resolve_left (Complex.ofReal_ne_zero.mpr ha)))

end OddPower

namespace Scale
open OddPower

variable {n k r : ℕ} {X : Table n r} {i j : Fin n} {l : Fin r}

lemma Known.field (h : Known (pattern X) i l j) (hx : Entries X)
    (hn : 0 < n) (hk : Nat.Coprime k n) : ∃ y, Rel n k (X i l j) y := by
  induction h with
  | absent h =>
    rw [not_not.mp h]
    exact ⟨0,0,1,by simp,by simp,by simp⟩
  | @fill i l j _ ih =>
    have hh (m) (hm : m ∈ univ.erase l) := ih m (mem_erase.mp hm).1
    choose! f hf using hh
    rw [hx.remaining]
    exact ⟨_,(entry hn k i j).sub (Rel.sum _ hf)⟩
  | @ratio i l j a b hp _ _ _ ih₁ ih₂ ih₃ =>
    obtain ⟨x,hx'⟩ := ih₁
    obtain ⟨y,hy'⟩ := ih₂
    obtain ⟨z,hz'⟩ := ih₃
    have hy := hy'.nonzero hn hk hp
    refine ⟨x*z/y,Rel.cancel ?_ hy' hy⟩
    rw [div_mul_cancel₀ _ hy,hx.rank]
    exact hx'.mul hz'

lemma Known.unique_image (h : Known (pattern X) i l j) (hx : Entries X)
    (hn : 0 < n) (hk : Nat.Coprime k n) : ∃! y, Rel n k (X i l j) y := by
  obtain ⟨y,hy⟩ := h.field hx hn hk
  exact ⟨y,hy,fun z hz => hz.transfer hy hn hk rfl⟩

end Scale
end RankCompetition.NR01.Transfer
