module

public import LogRank.FlipTestExtract

/-! At each sufficiently large length attain maximum depth even after two independent deletions and arbitrary flips indexed by half-length tags. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FlipTest

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally PairedSample
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

open Nested

theorem sqrt_scale (ha : 2^44 ≤ a) : (scale a).sqrt ≤ 2*a.sqrt := by
  let u := scale a
  have hs : 2^22 ≤ a.sqrt := Nat.le_sqrt.mpr ha
  have hx : u.sqrt ≤ 2*a.sqrt := by
    have hx := Nat.sqrt_le u
    have hy := Nat.sqrt_le_add a
    have hp : u ≤ 4*(a.sqrt*a.sqrt) := by
      have hz := (Nat.mul_le_mul_right a.sqrt hs)
      unfold u scale
      omega
    by_contra! hv
    have hu := Nat.mul_lt_mul_of_lt_of_lt hv hv
    nlinarith only [hu,hx,hp]
  exact hx

/-- A witness at every large length. Arbitrary independent deletions
of an eighth of each side are allowed before applying the flips. -/
theorem existence (ha : 2^44 ≤ a) :
    ∃ F : Fin (2^a) → Fin (2^a) → Bool,
      (commMatrix F).rank ≤ ground (scale a) ∧
      PolygonXC.Width (bitMatrix F) (ground (scale a)) ∧
      (∀ x, F x x = false) ∧
      Uniform F (ground (scale a)) ∧
      Resistant F a (a/2) ∧ Durable F (a/2) := by
  let u := scale a
  obtain ⟨P⟩ := board u
  let f := incidence P.L P.B
  have hw : PolygonXC.Width (bitMatrix f) (ground u) := P.one.width
  have hr : (commMatrix f).rank ≤ ground u := width_rank hw
  have hp : ExistsPairs f false u :=
    ⟨_,inferInstance,inferInstance,id,id,⟨P.rare.diag,P.rare.thin⟩⟩
  obtain ⟨l,e,he,h⟩ := original (a := a) hr hp
  have hm : base u+7 + a/2 ≤ a := by
    have hs : 2^22 ≤ a.sqrt := Nat.le_sqrt.mpr ha
    have hx : u.sqrt ≤ 2*a.sqrt := sqrt_scale ha
    unfold base degree
    have hh := (Nat.mul_le_mul_right a.sqrt hs).trans (Nat.sqrt_le a)
    omega
  have hc : 2^(a/2+6)*(ground u+1) ≤ 2^a := by
    have hc : ground u+1 ≤ 2^(base u+1) := by
      unfold ground
      rw [pow_succ]
      have := Nat.two_pow_pos (base u)
      omega
    exact (Nat.mul_le_mul_left _ hc).trans (by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega))
  let F := fun i j => f (l i) (e j)
  have hf : PolygonXC.Width (bitMatrix F) (ground u) := by
    obtain ⟨g,hg,hv⟩ := hw
    refine ⟨fun i => g (l i),fun i => hg (l i),fun j => ?_⟩
    obtain ⟨v,hv,he⟩ := hv (e j)
    exact ⟨v,hv,fun i => he (l i)⟩
  exact ⟨F,width_rank hf,hf,he,h,h.full (by omega) (by omega) hc,
    h.deletions (by omega) (by omega) hc⟩

end LogRank.FlipTest
