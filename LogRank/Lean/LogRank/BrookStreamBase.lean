module

public import LogRank.BrookOrder
public import LogRank.BrookExp
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-! The algebra generated jointly by the physical streams of the finitely many letters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open scoped Classical

variable {I R : Type} [CommRing R] [Algebra ℝ R] {X : ℝ → I → R}
    {P : Ideal R} {d n : ℕ}

def streamSubalg (X : ℝ → I → R) : Subalgebra ℝ (ℝ → R) :=
  Algebra.adjoin ℝ (Set.range (fun i s => X s i))

abbrev streamRing (X : ℝ → I → R) : Type := ↥(streamSubalg X)

def streamArg (X : ℝ → I → R) (i : I) : streamRing X :=
  ⟨fun s => X s i,Algebra.subset_adjoin ⟨i,rfl⟩⟩

def streamEval (X : ℝ → I → R) (s : ℝ) : streamRing X →ₐ[ℝ] R where
  toFun a := a.val s
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem streamEval_arg (X : ℝ → I → R) (s : ℝ) (i : I) :
    streamEval X s (streamArg X i) = X s i := rfl

@[simp] theorem streamEval_args (X : ℝ → I → R) (s : ℝ) :
    streamEval X s ∘ streamArg X = X s := rfl

theorem stream_ext {a b : streamRing X} (h : ∀ s, streamEval X s a = streamEval X s b) :
    a = b := Subtype.ext (funext h)

def streamIdeal (X : ℝ → I → R) (P : Ideal R) : Ideal (streamRing X) :=
  ⨅ s, Ideal.comap (streamEval X s).toRingHom P

theorem stream_mem {a : streamRing X} :
    a ∈ streamIdeal X P ↔ ∀ s, streamEval X s a ∈ P := by
  simp only [streamIdeal,Ideal.mem_iInf,Ideal.mem_comap]
  rfl

theorem stream_deep (hx : ∀ s, Deep P 1 (X s)) : Deep (streamIdeal X P) 1 (streamArg X) := by
  intro i
  rw [pow_one,stream_mem]
  intro s
  rw [streamEval_arg]
  simpa only [pow_one] using hx s i

theorem stream_map_pow {a : streamRing X} (ha : a ∈ streamIdeal X P ^ n) (s : ℝ) :
    streamEval X s a ∈ P^n := by
  have h : streamIdeal X P ≤ Ideal.comap (streamEval X s).toRingHom P :=
    iInf_le _ s
  exact (Ideal.le_comap_pow (streamEval X s).toRingHom (K := P) n)
    (pow_le_pow_left h n ha)

theorem stream_pow_of (X : ℝ → I → R) (hp : P^(d+1) = ⊥) :
    streamIdeal X P ^ (d+1) = ⊥ := by
  apply le_bot_iff.mp
  intro a ha
  change a = 0
  apply stream_ext
  intro s
  rw [map_zero]
  have h := stream_map_pow ha s
  rwa [hp,Ideal.mem_bot] at h

theorem stream_pow (_hx : ∀ s, Deep P 1 (X s)) (hp : P^(d+1) = ⊥) :
    streamIdeal X P ^ (d+1) = ⊥ :=
  stream_pow_of X hp

theorem stream_finite [Finite I] (hx : ∀ s, Deep P 1 (X s)) (hp : P^(d+1) = ⊥) :
    FiniteDimensional ℝ (streamRing X) := by
  refine Algebra.finite_adjoin_of_finite_of_isIntegral
    (Set.finite_range (fun i s => X s i)) ?_
  rintro _ ⟨i,rfl⟩
  apply IsIntegral.of_pow (Nat.succ_pos d)
  have hz : (fun s => X s i)^(d+1) = 0 := by
    funext s
    have hi : X s i ∈ P := by simpa only [pow_one] using hx s i
    have he := power_tall hi (d+1)
    rw [hp,Ideal.mem_bot] at he
    exact he
  rw [hz]
  exact isIntegral_zero

end LogRank.Square.Fast.Brook
