import ParityValFinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
/-! Scalar specialization of the integer coefficients of each letter and
the actual cut slope. Nothing about the word depends on the base field. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra F L]
  {z t d : K} {Z T a b c : L} {n : ℕ} {D G E : ℤ}
  {p q p' q' u v : ℕ → ℤ} {x : Vec K} {y : Vec L}


variable {ℓ : ℕ} [Fact ℓ.Prime] {U V : ℤ}

def slope (K : Type) [Field K] (G E U V : ℤ) : K :=
  -(G:K)*(U:K)/((E:K)*(V:K))

structure WordData (ℓ : ℕ) (G E U V : ℤ) (p q : ℕ → ℤ) : Prop where
  two : (2:ZMod ℓ)≠0
  g : (G:ZMod ℓ)≠0
  e : (E:ZMod ℓ)≠0
  num : (U:ZMod ℓ)≠0
  den : (V:ZMod ℓ)≠0
  all : ∀ j, (p j:ZMod ℓ)=(G:ZMod ℓ) ∧ (q j:ZMod ℓ)=0

theorem by_residue (h : Transcendental ℤ t) (ℓ : ℕ) [Fact ℓ.Prime] {C : Prop}
    (f : ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra (ZMod ℓ) L],
      ∀ (P : Place K L) (T : L), P.Red t T → Transcendental (ZMod ℓ) T → C) : C := by
  obtain ⟨V,u,rfl,hp,hu⟩ := extend_gauss h ℓ
  letI : CharP (ResidueField V) ℓ := hp
  let L := AlgebraicClosure (ResidueField V)
  let i := algebraMap (ResidueField V) L
  letI : CharP L ℓ := (CharP.charP_iff_prime_eq_zero (Fact.out : ℓ.Prime)).mpr (by
    rw [←map_natCast i,CharP.cast_eq_zero,map_zero])
  letI : Algebra (ZMod ℓ) L := ZMod.algebra L ℓ
  exact f L ⟨V,i⟩ _ ⟨u,rfl,rfl⟩ (hu L i)

variable [Algebra (ZMod ℓ) L]

theorem cast_lift (L : Type) [Field L] [Algebra (ZMod ℓ) L]
    {a : ℤ} (h : (a:ZMod ℓ)≠0) : (a:L)≠0 := by
  have hh := ((_root_.map_ne_zero (algebraMap (ZMod ℓ) L)).mpr h)
  rwa [map_intCast] at hh

namespace WordData
variable (H : WordData ℓ G E U V p q)
include H

theorem spec (L : Type) [Field L] [IsAlgClosed L] [Algebra (ZMod ℓ) L]
    (Z : L) {T : L} (ht : Transcendental (ZMod ℓ) T) :
    ∃ α β, Spec (ZMod ℓ) Z T (G:L) α β := by
  have h2 : (2:L)≠0 := by
    simpa only [map_ofNat] using (_root_.map_ne_zero (algebraMap (ZMod ℓ) L)).mpr H.two
  exact spectral h2 ht (isAlgebraic_int ..) (cast_lift L H.g) Z

theorem common (P : Place K L) (hT : P.Red t T) :
    P.Common G E t T p q := by
  have hg (j : ℕ) := congrArg (algebraMap (ZMod ℓ) L) (H.all j).1
  have he (j : ℕ) := congrArg (algebraMap (ZMod ℓ) L) (H.all j).2
  exact ⟨cast_lift L H.g,cast_lift L H.e,hT,
    fun j => by simpa only [map_intCast] using hg j,
    fun j => by simpa only [map_intCast,map_zero] using he j⟩

theorem cut_data (P : Place K L) :
    P.Red (slope K G E U V) (slope L G E U V) ∧
    slope L G E U V ≠ 0 ∧ slope L G E U V ∈ algebraicClosure (ZMod ℓ) L := by
  have h₁ := mul_ne_zero (cast_lift L H.e) (cast_lift L H.den)
  have hn : P.Red (-(G:K)) (-(G:L)) := by
    simpa only [zero_sub] using P.red_zero.sub (P.red_int G)
  let C := algebraicClosure (ZMod ℓ) L
  exact ⟨(hn.mul (P.red_int U)).div ((P.red_int E).mul (P.red_int V)) h₁,
    div_ne_zero (mul_ne_zero (neg_ne_zero.mpr (cast_lift L H.g)) (cast_lift L H.num)) h₁,
    C.div_mem (C.mul_mem (C.neg_mem (intCast_mem _ _)) (intCast_mem _ _))
      (C.mul_mem (intCast_mem _ _) (intCast_mem _ _))⟩

end WordData
#print axioms by_residue
#print axioms WordData.cut_data

end MAIS.CoinLine.Parity.Val
