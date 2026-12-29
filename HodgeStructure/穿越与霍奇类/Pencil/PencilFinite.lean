import PencilOrbit

open Module Submodule
noncomputable section

namespace PencilRows

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
  {I : Type*} [FiniteDimensional K V]
  (D : Rule K V I) (S : Set V)

theorem test_all {W : Type*} [AddCommGroup W] [Module K W] (E : V →ₗ[K] W) :
    (∀ n, ∀ v ∈ step D S n, E v = 0) ↔ ∀ v ∈ step D S (budget (K := K) S), E v = 0 := by
  refine ⟨fun h => h _,fun h n v hv => ?_⟩
  have hn : rows D S (budget (K := K) S) ≤ LinearMap.ker E :=
    span_le.mpr (fun w hw => LinearMap.mem_ker.mpr (h w hw))
  exact LinearMap.mem_ker.mp (hn (saturation D S n (subset_span hv)))

/-- Time-ordered applications, with the last intervention placed at the head. -/
def travel : List I → V → V
  | [], v => v
  | i::w, v => D.act i (travel w v)

omit [FiniteDimensional K V] in
theorem walk_mem (w : List I) {v : V} (hv : v ∈ S) :
    travel D w v ∈ step D S w.length := by
  induction w with
  | nil => exact hv
  | cons i w ih =>
    rw [List.length_cons,step]
    exact Or.inr ⟨i,_,ih,rfl⟩

omit [FiniteDimensional K V] in
theorem from_walk (n : ℕ) {x : V} (hx : x ∈ step D S n) :
    ∃ w : List I, w.length ≤ n ∧ ∃ v ∈ S, travel D w v = x := by
  induction n generalizing x with
  | zero => exact ⟨[],Nat.le_refl _,x,hx,rfl⟩
  | succ n ih =>
    rw [step] at hx
    rcases hx with hx | ⟨i,z,hz,rfl⟩
    · obtain ⟨w,hw,h⟩ := ih hx
      exact ⟨w,hw.trans (Nat.le_succ _),h⟩
    · obtain ⟨w,hw,v,hv,rfl⟩ := ih hz
      exact ⟨i::w,Nat.succ_le_succ hw,v,hv,rfl⟩

/-- Check all itineraries without assuming that any are commutative. -/
theorem walks {W : Type*} [AddCommGroup W] [Module K W] (E : V →ₗ[K] W) :
    (∀ w : List I, ∀ v ∈ S, E (travel D w v) = 0) ↔
    ∀ w : List I, w.length ≤ budget (K := K) S → ∀ v ∈ S, E (travel D w v) = 0 := by
  refine ⟨fun h w _ => h w, fun h w v hv => ?_⟩
  apply (test_all D S E).mpr _ _ _ (walk_mem D S w hv)
  intro x hx
  obtain ⟨v,hl,q,hq,rfl⟩ := from_walk D S _ hx
  exact h v hl q hq

end PencilRows
end