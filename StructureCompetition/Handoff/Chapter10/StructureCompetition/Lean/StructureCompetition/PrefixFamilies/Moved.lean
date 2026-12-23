module

public import StructureCompetition.PrefixFamilies.Targets
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.IsRealClosed.Real

/-! AFFINE-PREFIX §1. The correct cubic is the missing row of the translated target. -/
@[expose] public section
namespace StructureCompetition.PrefixFamilies
open Polynomial PencilSelection
open scoped Polynomial
noncomputable section

variable {Θ : Set Parameters} {S : Set ℝ} {p : ℝ[X]} {j r : ℕ}

def cubic (θ : Parameters) (p : ℝ[X]) :=
  hasseDeriv 3 p - (C θ.u * hasseDeriv 4 p + C θ.v * hasseDeriv 5 p + C θ.w * hasseDeriv 6 p)

theorem cubic_eval (θ : Parameters) (p : ℝ[X]) (q : ℝ) :
    eval q (cubic θ p) = missing θ (taylor q p) := by
  simp [cubic,missing,taylor_coeff]
  ring

theorem cubic_degree (θ : Parameters) (d : p.natDegree = 6) : (cubic θ p).natDegree = 3 := by
  have top : (hasseDeriv 3 p).natDegree = 3 := by rw [natDegree_hasseDeriv,d]
  have a := (natDegree_C_mul_le θ.u _).trans (natDegree_hasseDeriv_le p 4)
  have b := (natDegree_C_mul_le θ.v _).trans (natDegree_hasseDeriv_le p 5)
  have c := (natDegree_C_mul_le θ.w _).trans (natDegree_hasseDeriv_le p 6)
  unfold cubic
  refine (natDegree_sub_eq_left_of_natDegree_lt ?_).trans top
  exact (natDegree_add_le ..).trans_lt (max_lt ((natDegree_add_le ..).trans_lt
    (max_lt (by omega) (by omega))) (by omega))

theorem translate_six (θ : Parameters) (d : p.natDegree = 6) :
    ∃ q, runs θ 0 (taylor q p) := by
  obtain ⟨q,hq⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := cubic θ p)
    (by rw [cubic_degree _ d];exact ⟨1,rfl⟩)
  rw [IsRoot,cubic_eval] at hq
  exact ⟨q,runs_zero.mpr ((mem_space θ).mpr ⟨by rw [natDegree_taylor,d],hq⟩)⟩

/-- The scale set {1} allows translations. The full real set allows all invertible affine maps. -/
def movedImage (Θ : Set Parameters) (S : Set ℝ) (j r : ℕ) : Set (VectorAt r) :=
  {v | ∃ p : ℝ[X], p.natDegree = r ∧ p ≠ 0 ∧
    (∃ a ∈ S, a ≠ 0 ∧ ∃ q, attainable Θ j (p.comp (C a * X + C q))) ∧ vector r p = v}

theorem moved_bound (h : (movedImage Θ S j r).Nonempty) : r ≤ 6*2^j := by
  obtain ⟨_,p,d,_,⟨a,_,ha,q,θ,_,run⟩,_⟩ := h
  have cap := run.bound
  have hd : (C a*X + C q).natDegree = 1 := by
    rw [natDegree_add_C,natDegree_C_mul ha,natDegree_X]
  rwa [natDegree_comp,d,hd,mul_one] at cap

theorem moved_cover (hne : Θ.Nonempty) (one : (1:ℝ) ∈ S)
    (all : ∀ θ : Parameters, ∀ p : ℝ[X], p.natDegree = r → ∃ q, runs θ j (taylor q p)) :
    domain r ⊆ movedImage Θ S j r := by
  obtain ⟨θ,hθ⟩ := hne
  intro v hv
  obtain ⟨d,nz⟩ := polynomial_degree hv
  obtain ⟨q,hq⟩ := all θ _ d
  refine ⟨_,d,nz,⟨1,one,one_ne_zero,q,θ,hθ,?_⟩,funext (polynomial_coeff v)⟩
  rw [map_one,one_mul]
  exact hq

def movedMaxima (Θ : Set Parameters) (S : Set ℝ) (j r : ℕ) :=
  IsGreatest {k | (interior (movedImage Θ S j k)).Nonempty} r ∧
  IsGreatest {k | domain k ⊆ closure (movedImage Θ S j k)} r

theorem moved_max (sub : domain (6*2^j) ⊆ movedImage Θ S j (6*2^j)) :
    movedMaxima Θ S j (6*2^j) := by
  refine ⟨⟨(domain_nonempty _).mono (interior_maximal sub (domain_open _)),?_⟩,
    ⟨sub.trans subset_closure,?_⟩⟩
  · intro x hx
    exact moved_bound (Set.Nonempty.mono interior_subset hx)
  intro x hx
  exact moved_bound (closure_nonempty_iff.mp ((domain_nonempty x).mono hx))

theorem affine_first (hne : Θ.Nonempty) (one : (1:ℝ) ∈ S) :
    movedMaxima Θ S 0 6 ∧ movedMaxima Θ S 1 12 := by
  constructor
  · exact moved_max (j:=0) (moved_cover hne one fun θ _ d => translate_six θ d)
  apply moved_max (j:=1)
  apply moved_cover hne one
  intro θ p d
  refine ⟨0,?_⟩
  rw [taylor_zero]
  exact exact_one θ (by omega) d.le

end
end StructureCompetition.PrefixFamilies
