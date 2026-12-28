import OrbitScaling
import OrbitOpenProgram

/-! Differential and exact coverage for a single added product. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 22000


open Filter Topology
namespace Recipe

variable {n r h : ℕ} {V : Reg} {s : Recipe n ℝ[X]}

def turn {R : Type} [CommRing R] (b : Fin n) (shift : Bool) (i : Fin n) : R :=
  if shift ∧ i = b then 1 else 0

def pivot (b : Fin n) (shift : Bool) (v : Dir n) : ℝ[X] :=
  X + C (if shift then v b else 0)

theorem pivot_first (b : Fin n) (shift : Bool) :
    first (pivot b shift) (turn b shift) := by
  cases shift
  · simpa [first,pivot,turn,comb] using (Jet.const (E:=Dir n) X)
  · simpa [first,pivot,turn,comb,mul_ite] using Jet.shift b

def middle {R : Type} [CommRing R] (w : Recipe n R)
    (b : Fin n) (shift : Bool) (l : R) (i : Fin n) :=
  w.dmean i + l * turn b shift i

theorem middle_map {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T)
    (w : Recipe n R) (b : Fin n) (shift : Bool) (l : R) (i : Fin n) :
    φ (w.middle b shift l i) = (w.map φ).middle b shift (φ l) i := by
  simp [middle,dmean,turn,Recipe.map,apply_ite (⇑φ)]

structure Inputs (w : Recipe n ℝ[X]) (V : Reg) : Prop where
  left : Held V w.u w.du
  right : Held V w.v w.dv
  read : Held V w.d w.dd

theorem single_power {w : Recipe (r+1) ℝ[X]} (hs : w.Inputs V)
    (bound : bounded V h) (deg : h+h = r)
    (b : Fin (r+1)) (shift : Bool) (hp : w.mean = X^r)
    (l : ℝ[X]) (hl : derivative w.mean = l)
    (M : Square (r+1) ℤ) (A B : Square (r+1) K)
    (heval : ∀ i j, (M i j : ℝ) = (w.middle b shift l j).eval (i.val : ℝ))
    (cast : ∀ i j, (M i j : K) = A i j) (inv : A*B=1) :
    domain r ⊆ attainable V 1 r := by
  have fd (x) : (w.mix x).natDegree ≤ r := by
    refine (natDegree_add_le ..).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans ((Nat.add_le_add (bound _ (hs.left.run x))
        (bound _ (hs.right.run x))).trans_eq deg)
    · exact (bound _ (hs.read.run x)).trans (by omega)
  let f := fun x => (w.mix x).comp (pivot b shift x)
  have e : pivot b shift 0 = X := by simp [pivot]
  have df : first f (w.middle b shift l) := by
    have d := w.first_mix.comp (pivot_first b shift) e fd
    rw [mix_zero,hl] at d
    exact d
  have f0 : f 0 = X^r := by dsimp [f]; rw [e,comp_X,mix_zero,hp]
  have degree (x) : (f x).natDegree ≤ r := by
    dsimp [f,pivot]
    rw [natDegree_comp,natDegree_add_C,natDegree_X,mul_one]
    exact fd x
  have hf (x) : reach V 1 (f x) := by
    refine ⟨w.mix x,line.one (hs.left.run x) (hs.right.run x) (hs.read.run x),
      1,(if shift then x b else 0),one_ne_zero,?_⟩
    simp only [map_one,one_mul,f,pivot]
  have hit := df.certified_cover degree M A B heval cast inv (U:=Set.univ) univ_mem
  rw [f0] at hit
  apply from_power
  filter_upwards [hit] with y hy
  obtain ⟨x,_,eq⟩ := hy
  exact ⟨f x,hf x,degree x,eq⟩

#print axioms single_power
end Recipe
end
end MF25.FullOrbit
