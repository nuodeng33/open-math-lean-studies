import KSFinalGfBuild

namespace KSFinal
namespace GraphFour

open Finset CarrierUnion

variable {I T K : Type*} [DecidableEq I] [Fintype I] [Fintype T] [Fintype K]

def Combined (U : T → (I → ℕ) → Prop) (want : K → T) (b : I → ℕ) :=
  ∃ a : K → I → ℕ, (∀ k, U (want k) (a k)) ∧ (∑ k, a k) ≤ b

def Network (U : T → (I → ℕ) → Prop) (want : K → T) (b : I → ℕ) :=
  Possible (fun j : Labels U => j.1) want (paint (need U)) b

/-- One fixed finite network simultaneously serves every injective
list of targets, with resource addition across the list. -/
theorem tensor (U : T → (I → ℕ) → Prop)
    (up : ∀ t a b, U t a → a ≤ b → U t b) (z : ∀ t, ¬ U t 0)
    (want : K → T) (w : Function.Injective want) (b : I → ℕ) :
    Network U want b ↔ Combined U want b := by
  classical
  have nz (j : Labels U) : need U j ≠ 0 :=
    fun e => z _ (e ▸ (show U j.1 (need U j) from j.2.property.1))
  let _ := nonempty_slots (need U) nz
  unfold Network
  rw [possible_iff _ _ _ w]
  unfold Reserve
  simp_rw [count_slots]
  constructor
  · rintro ⟨f,h,t⟩
    exact ⟨fun k => need U (f k),
      fun k => (cover U up _ _).mp ⟨f k,h k,le_rfl⟩,t⟩
  rintro ⟨a,h,t⟩
  choose f e p using fun k => (cover U up _ _).mpr (h k)
  exact ⟨f,e,(sum_le_sum fun k _ => p k).trans t⟩

theorem single (U : T → (I → ℕ) → Prop)
    (up : ∀ t a b, U t a → a ≤ b → U t b) (z : ∀ t, ¬ U t 0)
    (t : T) (b : I → ℕ) : Network U (fun _ : Unit => t) b ↔ U t b := by
  rw [tensor U up z _ (fun _ _ _ => Subsingleton.elim _ _)]
  constructor
  · rintro ⟨a,h,p⟩
    exact up _ _ _ (h ()) (by simpa using p)
  intro h
  exact ⟨fun _ => b,fun _ => h,by simp⟩

omit [Fintype K] in
theorem direct_sum (U : T → (I → ℕ) → Prop)
    (up : ∀ t a b, U t a → a ≤ b → U t b) (z : ∀ t, ¬ U t 0)
    (want : K → T) (b : I → ℕ) :
    (∀ k, Network U (fun _ : Unit => want k) b) ↔ ∀ k, U (want k) b :=
  forall_congr' fun k => single U up z (want k) b

end GraphFour
end KSFinal
