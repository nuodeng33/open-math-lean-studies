import IsoFramePrimitive

namespace IsoFrame

variable {R : Type*} [AddCommGroup R] [Module ℤ R]
variable (B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ)

/-- Correct the dual by the old duals. This leaves the new unit pairing unchanged. -/
theorem correct_dual {I : Type*} [Fintype I] [DecidableEq I]
    (a b : I → R) (hab : ∀ i k, B (a i) (b k) = if i = k then 1 else 0)
    (x y : R) (hxy : B x y = 1) (hxb : ∀ k, B x (b k) = 0) :
    ∃ y' : R, B x y' = 1 ∧ ∀ i, B (a i) y' = 0 := by
  refine ⟨y - ∑ k, B (a k) y • b k, ?_, ?_⟩
  · simp [map_sum, hxb, hxy]
  · intro i
    simp [map_sum, hab]

variable [Module.Free ℤ R] [Module.Finite ℤ R]
variable (hB : ∀ x y, B x y = B y x) (hU : Function.Surjective B)

include hB hU

/-- Only the first endpoints have to be mutually orthogonal. The last pair costs
one rank and every previous pair costs at most two. -/
theorem exists_frame_fin {n : ℕ} (hs : 2 * n ≤ Module.finrank ℤ R + 1) :
    ∃ a b : Fin n → R, (∀ i k, B (a i) (b k) = if i = k then 1 else 0) ∧
      (∀ i k, i ≠ k → B (a i) (a k) = 0) := by
  induction n with
  | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a, b, hab, haa⟩ := ih (by omega)
    have hlt : Fintype.card (Fin n ⊕ Fin n) < Module.finrank ℤ R := by
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
    obtain ⟨x, y, hxy, hx⟩ := perpendicular_pair B hB hU (Sum.elim a b) hlt
    have hxa (i : Fin n) : B x (a i) = 0 := hx (Sum.inl i)
    obtain ⟨y', hxy', hay'⟩ := correct_dual B a b hab x y hxy fun i => hx (Sum.inr i)
    refine ⟨Fin.cons x a, Fin.cons y' b, ?_, ?_⟩
    · intro i k
      refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) k
      · simpa using hxy'
      · simpa [Ne.symm (Fin.succ_ne_zero v)] using hx (Sum.inr v)
      · simpa using hay' u
      · simpa using hab u v
    · intro i k
      refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) k
      · simp
      · simpa [Ne.symm (Fin.succ_ne_zero v)] using hxa v
      · simpa [hB (a u) x] using hxa u
      · simpa using haa u v

/-- Relabel the integral probes by any finite index set. -/
theorem exists_frame_of_rank {J : Type*} [Fintype J] [DecidableEq J]
    (hs : 2 * Fintype.card J ≤ Module.finrank ℤ R + 1) :
    ∃ a b : J → R, (∀ i k, B (a i) (b k) = if i = k then 1 else 0) ∧
      (∀ i k, i ≠ k → B (a i) (a k) = 0) := by
  let e := Fintype.equivFin J
  obtain ⟨a, b, hab, haa⟩ := exists_frame_fin B hB hU hs
  refine ⟨a ∘ e, b ∘ e, ?_, fun i k h => haa (e i) (e k) (e.injective.ne h)⟩
  intro i k
  simp only [Function.comp_apply, hab, e.injective.eq_iff]

/-- The rank twenty summand in the marked K3 lattice supplies ten integral probes. -/
theorem exists_frame (hR : Module.finrank ℤ R = 20)
    {J : Type*} [Fintype J] [DecidableEq J] (hs : Fintype.card J ≤ 10) :
    ∃ a b : J → R, (∀ i k, B (a i) (b k) = if i = k then 1 else 0) ∧
      (∀ i k, i ≠ k → B (a i) (a k) = 0) :=
  exists_frame_of_rank B hB hU (by omega)

end IsoFrame
