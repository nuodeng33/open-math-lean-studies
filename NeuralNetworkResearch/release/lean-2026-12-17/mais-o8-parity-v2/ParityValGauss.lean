import ParityValDominates
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Algebra.ZMod
/-! Extend Gauss specialization without assuming completeness, rank or a
particular normalization of the auxiliary valuation. The residue parameter
stays transcendental after *any* field embedding. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]

theorem extend_gauss {t : K} (h : Transcendental ℤ t) (p : ℕ) [Fact p.Prime] :
    ∃ (V : ValuationSubring K) (u : V), (u:K)=t ∧
      CharP (ResidueField V) p ∧
      ∀ (L : Type) [Field L] [Algebra (ZMod p) L] (i : ResidueField V →+* L),
        Transcendental (ZMod p) (i (residue V u)) := by
  let φ := (aeval (R:=ℤ) t).toRingHom
  let g := Int.castRingHom (ZMod p)
  obtain ⟨V,f,hf,hg⟩ := dominate φ (transcendental_iff_injective.mp h) (mapRingHom g)
  refine ⟨V,f X,(hf X).trans (aeval_X t),?_,?_⟩
  · have hp := (hg (p:ℤ[X])).mpr (by
      rw [map_natCast,←map_natCast (C : ZMod p →+* (ZMod p)[X]) p,CharP.cast_eq_zero, map_zero])
    rw [map_natCast,map_natCast] at hp
    exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp
  · intro L _ _ i
    let ψ := i.comp ((residue V).comp f)
    have he : ψ = (aeval (R:=ZMod p) (ψ X)).toRingHom.comp (mapRingHom g) := by
      apply Polynomial.ringHom_ext
      · intro a
        rw [show (C a : ℤ[X])=(a:ℤ[X]) from map_intCast C a]
        rw [map_intCast,map_intCast]
      · simp
    rw [transcendental_iff]
    intro Q
    obtain ⟨P,rfl⟩ := Polynomial.map_surjective g (ZMod.ringHom_surjective g) Q
    intro hP
    have hz : ψ P=0 := (DFunLike.congr_fun he P).trans hP
    exact (hg P).mp (i.injective (hz.trans (map_zero i).symm))

theorem zero_place {k : Type} [Field k] [Algebra k K] {u : K}
    (h : Transcendental k u) :
    ∃ (V : ValuationSubring K) (x : V), (x:K)=u ∧ residue V x=0 := by
  obtain ⟨V,f,hf,hg⟩ := dominate (aeval (R:=k) u).toRingHom
    (transcendental_iff_injective.mp h) (evalRingHom (0:k))
  exact ⟨V,f X,(hf X).trans (aeval_X u),(hg X).mpr eval_X⟩

#print axioms extend_gauss
#print axioms zero_place

end MAIS.CoinLine.Parity.Val
