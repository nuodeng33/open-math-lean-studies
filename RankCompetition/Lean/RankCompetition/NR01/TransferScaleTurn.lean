module

public import RankCompetition.NR01.TransferScaleExtend

/-! The automorphism taking a primitive root to a designated
primitive power acts on every entry of an arbitrary complex
factorization, including entries outside the coefficient field. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale
open RankCompetition.NR01.Odd OddPower

variable {n k : ℕ}

lemma reverse_pow {z : ℂ} (hn : 0 < n) (hz : IsPrimitiveRoot z n)
    (hk : Nat.Coprime k n) (P : ℤ[X]) (hp : aeval (z ^ k) P = 0) : aeval z P = 0 := by
  obtain ⟨Q,hQ⟩ := minpoly.isIntegrallyClosed_dvd ((hz.pow_of_coprime k hk).isIntegral hn) hp
  rw [hQ,← hz.minpoly_eq_pow_coprime hk,map_mul,minpoly.aeval,zero_mul]

lemma coefficient {z : ℂ} (hn : 0 < n) (hz : IsPrimitiveRoot z n) (hk : Nat.Coprime k n) :
    let A := Algebra.adjoin ℤ ({z} : Set ℂ)
    ∃ e : A ≃+* A, ∀ x : A, ∀ P : ℤ[X], aeval z P = x.val →
      (e x).val = aeval (z^k) P := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let A := Algebra.adjoin ℤ ({z} : Set ℂ)
  have eq : A = Algebra.adjoin ℤ ({z^k} : Set ℂ) := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      apply Set.singleton_subset_iff.mpr
      obtain ⟨i,_,hi⟩ := (hz.pow_of_coprime k hk).eq_pow_of_pow_eq_one hz.pow_eq_one
      have ht := Subalgebra.pow_mem (Algebra.adjoin ℤ ({z^k} : Set ℂ))
        (Algebra.self_mem_adjoin_singleton _ _) i
      rw [hi] at ht
      exact ht
    apply Algebra.adjoin_le
    exact Set.singleton_subset_iff.mpr
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ _) k)
  have mem (P : ℤ[X]) : aeval (z^k) P ∈ A := by
    rw [eq]
    exact aeval_mem_adjoin_singleton _ _
  choose p hp using (fun x : A => Algebra.adjoin_eq_exists_aeval ℤ z x)
  let f (x : A) : A := ⟨aeval (z^k) (p x),mem _⟩
  have hf (x : A) (P : ℤ[X]) (h : aeval z P = x.val) : (f x).val = aeval (z^k) P := by
    exact sub_eq_zero.mp (by
      rw [show (f x).val = aeval (z^k) (p x) from rfl,← map_sub]
      exact primitive_relation_pow hn hz hk _ (by rw [map_sub,h,hp,sub_self]))
  let g : A →+* A := {
    toFun := f
    map_zero' := Subtype.ext (by rw [hf _ 0 (by simp)];simp)
    map_one' := Subtype.ext (by rw [hf _ 1 (by simp)];simp)
    map_add' := fun x y => Subtype.ext (by
      rw [hf _ (p x+p y) (by rw [map_add,hp,hp];rfl),map_add];rfl)
    map_mul' := fun x y => Subtype.ext (by
      rw [hf _ (p x*p y) (by rw [map_mul,hp,hp];rfl),map_mul];rfl) }
  have hg : Function.Bijective g := by
    constructor
    · intro x y h
      have h₀ : aeval (z^k) (p x) = aeval (z^k) (p y) := congrArg Subtype.val h
      have hh := reverse_pow hn hz hk (p x-p y) (by rw [map_sub,h₀,sub_self])
      rw [map_sub,hp,hp] at hh
      exact Subtype.ext (sub_eq_zero.mp hh)
    intro y
    have hy : y.val ∈ Algebra.adjoin ℤ ({z^k} : Set ℂ) := eq ▸ y.property
    obtain ⟨P,hP⟩ := Algebra.adjoin_mem_exists_aeval ℤ (z^k) hy
    exact ⟨⟨aeval z P,aeval_mem_adjoin_singleton _ _⟩,
      Subtype.ext ((hf _ P rfl).trans hP)⟩
  exact ⟨RingEquiv.ofBijective g hg,hf⟩

theorem automorphism (hn : 0 < n) (hk : Nat.Coprime k n) :
    ∃ σ : ℂ ≃+* ℂ, σ (generator n) = generator n ^ k := by
  have hz : IsPrimitiveRoot (generator n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  obtain ⟨e,he⟩ := coefficient hn hz hk
  obtain ⟨σ,hσ⟩ := extend_coeff e
  let x : Algebra.adjoin ℤ ({generator n} : Set ℂ) :=
    ⟨generator n,Algebra.self_mem_adjoin_singleton _ _⟩
  refine ⟨σ,(hσ x).trans ?_⟩
  exact (he x X (aeval_X _)).trans (aeval_X _)

end RankCompetition.NR01.Transfer.Scale
