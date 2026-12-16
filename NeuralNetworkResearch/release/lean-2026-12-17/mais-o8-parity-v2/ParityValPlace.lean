import ParityValGauss
import Mathlib.FieldTheory.AlgebraicClosure
/-! Normalized reduction to an arbitrary extension of the residue field.
A second place at a transcendental parameter's zero fixes every algebraic
constant as a unit when nonzero. This will replace coefficient extraction
in the two finite-residue loop cases. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K L F : Type} [Field K] [Field L] [Field F]

structure Place (K L : Type) [Field K] [Field L] where
  V : ValuationSubring K
  i : ResidueField V →+* L

namespace Place

def Red (P : Place K L) (x : K) (y : L) : Prop :=
  ∃ a : P.V, (a:K)=x ∧ P.i (residue P.V a)=y

variable {P : Place K L} {x y z : K} {a b c : L}

theorem Red.mem (h : P.Red x a) : x∈P.V := by
  obtain ⟨u,rfl,_⟩ := h
  exact u.2

theorem Red.uniq (hx : P.Red x a) (hy : P.Red x b) : a=b := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,he,rfl⟩ := hy
  cases (show v=u from Subtype.ext he)
  rfl

theorem reduce (P : Place K L) (h : x∈P.V) : ∃ a, P.Red x a :=
  ⟨_,⟨x,h⟩,rfl,rfl⟩

theorem red_zero (P : Place K L) : P.Red 0 0 := ⟨0,rfl,by simp⟩
theorem red_one (P : Place K L) : P.Red 1 1 := ⟨1,rfl,by simp⟩
theorem red_int (P : Place K L) (n : ℤ) : P.Red n n :=
  ⟨n,by simp,by simp⟩

theorem Red.add (hx : P.Red x a) (hy : P.Red y b) : P.Red (x+y) (a+b) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u+v,rfl,by simp⟩

theorem Red.sub (hx : P.Red x a) (hy : P.Red y b) : P.Red (x-y) (a-b) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u-v,rfl,by simp⟩

theorem Red.mul (hx : P.Red x a) (hy : P.Red y b) : P.Red (x*y) (a*b) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  obtain ⟨v,rfl,rfl⟩ := hy
  exact ⟨u*v,rfl,by simp⟩

theorem Red.pow (hx : P.Red x a) (n : ℕ) : P.Red (x^n) (a^n) := by
  obtain ⟨u,rfl,rfl⟩ := hx
  exact ⟨u^n,by simp,by simp⟩

theorem Red.ne (hx : P.Red x a) (ha : a≠0) : x≠0 := by
  rintro rfl
  exact ha (hx.uniq P.red_zero)

theorem inv_zero_of_out (P : Place K L) (hx : x∉P.V) : P.Red x⁻¹ 0 := by
  let u := (⟨x⁻¹,(P.V.mem_or_inv_mem x).resolve_left hx⟩ : P.V)
  refine ⟨u,rfl,?_⟩
  suffices residue P.V u = 0 by simp [this]
  by_contra hu
  have h := (P.V.valuation_eq_one_iff u).mp ((residue_ne_zero_iff_isUnit _).mp hu)
  change P.V.valuation x⁻¹=1 at h
  rw [map_inv₀,inv_eq_one] at h
  exact hx (P.V.mem_of_valuation_le_one _ h.le)

theorem Red.inv (hx : P.Red x a) (ha : a≠0) : P.Red x⁻¹ a⁻¹ := by
  have hm : x⁻¹∈P.V := by
    by_contra hn
    have h := P.inv_zero_of_out hn
    rw [inv_inv] at h
    exact ha (hx.uniq h)
  obtain ⟨c,hc⟩ := P.reduce hm
  have h := hx.mul hc
  rw [mul_inv_cancel₀ (hx.ne ha)] at h
  have hc' : a*c=1 := h.uniq P.red_one
  exact (eq_inv_of_mul_eq_one_right hc') ▸ hc

theorem Red.div (hx : P.Red x a) (hy : P.Red y b) (hb : b≠0) : P.Red (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv];exact hx.mul (hy.inv hb)

theorem Red.small_mul (hx : P.Red x 0) (hy : y∈P.V) : P.Red (x*y) 0 := by
  obtain ⟨b,hb⟩ := P.reduce hy
  simpa only [zero_mul] using hx.mul hb

theorem Red.not_unit (hx : P.Red x 0) (hy : x⁻¹∈P.V) : x=0 := by
  by_contra h
  have he := hx.small_mul hy
  rw [mul_inv_cancel₀ h] at he
  exact zero_ne_one (he.uniq P.red_one)

end Place

theorem auxiliary [Algebra F K] {x : K} (h : Transcendental F x) :
    ∃ (V : ValuationSubring K) (u : V), (u:K)=x ∧ residue V u=0 ∧
      ∀ c : K, IsAlgebraic F c → c∈V := by
  let k := algebraicClosure F K
  have hh : Transcendental k x := by
    intro he
    apply h
    rw [←mem_algebraicClosure_iff,algebraicClosure.eq_restrictScalars_of_isAlgebraic F k K]
    exact mem_algebraicClosure_iff.mpr he
  obtain ⟨V,f,hf,hg⟩ := dominate (aeval (R:=k) x).toRingHom
    (transcendental_iff_injective.mp hh) (evalRingHom (0:k))
  refine ⟨V,f X,(hf X).trans (aeval_X x),(hg X).mpr eval_X,fun c hc => ?_⟩
  let v : k := ⟨c,mem_algebraicClosure_iff.mpr hc⟩
  have he : (f (C v):K) = c := (hf (C v)).trans (aeval_C x v)
  exact he ▸ (f (C v)).2

#print axioms Place.Red.inv
#print axioms auxiliary

end MAIS.CoinLine.Parity.Val
