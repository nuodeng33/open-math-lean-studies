module

public import RankCompetition.TR05.CubeCorners

/-!
Each accepted coordinate either belongs to an ordinary corner star
or follows from one of the displayed polar limits.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Binary

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Growth
variable {d k j : ℕ}

open RankCompetition.TR05.Confluence Filter
open scoped Topology
variable (a b c : Fin d) (base : Fin k → Row d)

def both (i j : Fin d) := 2^i.val ||| 2^j.val

theorem both_corner (i j : Fin d) : vertex d (both i j) = corner {i,j} := by
  have e : binary d (both i j) = {i,j} := by
    ext t
    simp only [in_binary,both,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,
      decide_eq_true_eq,mem_insert,mem_singleton,Fin.ext_iff]
    exact or_congr eq_comm eq_comm
  rw [vertex,e]

variable (A : Fin k → ℕ)
def centers (d : ℕ) (A : Fin k → ℕ) (i : Fin k) := binary d (A i)

def allowed (m : ℕ) : Bool := decide
  (m = 0 ∨ (∃ i : Fin d, m = 2^i.val) ∨ (∃ j : Fin k, m ∈ around d (A j)) ∨
    (∃ i : Fin d, a ≠ i ∧ m = both a i) ∨
    (b ≠ c ∧ m = both b c) ∨
    (∃ i : Fin d, a ≠ i ∧ b ≠ i ∧ m = both b i ∧ ∃ j, both a i ∈ around d (A j)))

theorem provide {m : ℕ} (h : allowed a b c A m = true) :
    vertex d m ∈ attainable (frame a b c (centers d A)) := by
  rw [allowed,decide_eq_true_eq] at h
  rcases h with rfl|⟨i,rfl⟩|⟨j,hj⟩|⟨i,hi,rfl⟩|⟨hbc,rfl⟩|⟨i,h₁,h₂,rfl,j,hj⟩
  · exact steady (vertex_zero a b c (centers d A))
  · exact steady fun t => vertex_single _ _ _ _ t i
  · exact steady (star a b c (centers d A) (i:=j) rfl hj)
  · rw [both_corner]
    exact pair_limit _ _ _ _ _ _ hi (leading ..)
  · rw [both_corner]
    exact pair_limit _ _ _ _ _ _ hbc (as_constant _ _ _ _ fun _ ht => (triangular _ _ _ _ ht).2.2)
  rw [both_corner]
  apply pair_limit _ _ _ _ _ _ h₂
  apply secondary
  intro t
  rw [← pair_iff _ _ _ _ a i h₁,← both_corner]
  exact star a b c (centers d A) (i:=j) rfl hj t

theorem provide_all (l : List ℕ) (h : l.all (allowed a b c A) = true) :
    fixed d l ≤ attainable (frame a b c (centers d A)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨m,hm,rfl⟩
  exact provide _ _ _ _ (List.all_eq_true.mp h m hm)

end RankCompetition.TR05.Binary
