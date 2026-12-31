import EllipticForest

noncomputable section
open scoped ComplexConjugate Classical
namespace KSElliptic
open Module

variable {I V : Type} [Fintype I] [DecidableEq I] [AddCommGroup V] [Module ℝ V]
  {S : System I V}

namespace System
variable (S : System I V)

def off (i : I) : V →ₗ[ℝ] (I → ℂ) :=
  LinearMap.pi fun k => if k=i then 0 else S.entry i k

theorem atOff (i j : I) (x : V) :
    S.off i x j = if j=i then 0 else S.entry i j x := by
  by_cases h : j=i <;> simp [off,h]

theorem diagonal (i : I) (x : V) (h : S.off i x = 0) (k : I) (hne : k ≠ i) :
    S.entry i k x = 0 := by
  have := congrFun h k
  simpa only [atOff,ite_eq_right hne,Pi.zero_apply] using this

theorem cap (i : I) : finrank ℝ (LinearMap.ker (S.off i)) ≤ 2 := by
  let f := (S.entry i i).domRestrict (LinearMap.ker (S.off i))
  have hi : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply S.inj i
    intro j
    rw [map_sub]
    by_cases he : j=i
    · subst j
      exact sub_eq_zero.mpr h
    · rw [S.diagonal i a.val a.property j he,S.diagonal i b.val b.property j he,sub_zero]
  simpa using LinearMap.finrank_le_finrank_of_injective hi

end System

theorem scalar_line {z t : ℂ} (hz : z ≠ 0) (A : Submodule ℝ ℂ)
    (h : ∀ c ∈ A, z * conj c + c * conj t = 0) : finrank ℝ A ≤ 1 := by
  have hv : A ≠ ⊤ := by
    intro eq
    subst A
    have hu := h 1 Submodule.mem_top
    simp only [map_one,mul_one,one_mul] at hu
    have hu' : conj t = -z := by rw [eq_neg_iff_add_eq_zero,add_comm]; exact hu
    have hi := h Complex.I Submodule.mem_top
    rw [Complex.conj_I,hu',mul_neg,mul_neg,mul_comm Complex.I,
      ← neg_add,← two_mul] at hi
    exact mul_ne_zero two_ne_zero (mul_ne_zero hz Complex.I_ne_zero) (neg_eq_zero.mp hi)
  have hf := Submodule.finrank_lt hv
  rw [Complex.finrank_real_complex] at hf
  omega

namespace Tree
variable (T : Tree S)

theorem joint (i j : I) (hij : i ≠ j)
    (h : ∀ v ∈ T.P, ∀ k, k ≠ i → k ≠ j → S.entry i k v = 0)
    (x : V) (hx : S.off i x = 0) (v : V) (hv : v ∈ T.P) :
    S.entry i i x * conj (S.entry i j v) + S.entry i j v * conj (S.entry j j x) = 0 := by
  have he := S.polar i j hij x v
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro k _ hk
      rw [S.diagonal i x hx k hk,zero_mul]),
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
      intro k _ hk
      by_cases hki : k=i
      · subst k
        rw [S.symm j i x,S.diagonal i x hx j hij.symm,map_zero,mul_zero]
      · rw [h v hv k hki hk,zero_mul]),
    S.symm j i v] at he
  exact he

theorem rowCost [Nontrivial I] (i : I) :
    finrank ℝ (T.P.map (S.off i)) ≤
      if LinearMap.ker (S.off i) = ⊥ then 2 else 1 := by
  classical
  obtain ⟨j,hij,h⟩ := T.neighbor i
  let A := T.P.map (S.entry i j)
  let f := LinearMap.single ℝ (fun _ : I => ℂ) j
  have hs : T.P.map (S.off i) ≤ A.map f := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨S.entry i j v,⟨v,hv,rfl⟩,?_⟩
    funext k
    rw [System.atOff]
    by_cases he : k=j
    · subst k
      simp [f,hij.symm]
    · by_cases he' : k=i
      · subst k
        simp [f,hij]
      · simp [f,he,he',h v hv k he' he]
  refine le_trans (Submodule.finrank_mono hs) (le_trans (Submodule.finrank_map_le f A) ?_)
  split
  · simpa using Submodule.finrank_le A
  · next hn =>
      obtain ⟨x,hx,hxn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
      have hz : S.entry i i x ≠ 0 := by
        intro he
        apply hxn
        apply S.inj i
        intro k
        by_cases hh : k=i
        · exact hh.symm ▸ he
        · exact S.diagonal i x hx k hh
      apply scalar_line (t := S.entry j j x) hz
      rintro _ ⟨v,hv,rfl⟩
      exact T.joint i j hij h x hx v hv

end Tree
end KSElliptic
