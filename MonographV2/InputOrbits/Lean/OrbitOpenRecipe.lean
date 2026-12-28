import OrbitOpenResidue
/-! Two product lines, a free readout and a change of variable. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection Filter Topology
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1500000

@[ext] structure Recipe (n : ℕ) (R : Type) where
  u : R
  v : R
  d : R
  e : R
  w : R
  du : Fin n → R
  dv : Fin n → R
  dd : Fin n → R
  de : Fin n → R
  dw : Fin n → R

namespace Recipe
variable {n : ℕ} {R S : Type} [CommRing R] [CommRing S]

def mean (s : Recipe n R) : R := s.u * s.v + s.d
def value (s : Recipe n R) : R := (s.mean + s.e) * (s.mean - s.e) + s.w
def dmean (s : Recipe n R) (i : Fin n) : R := s.du i * s.v + s.u * s.dv i + s.dd i
def dvalue (s : Recipe n R) (i : Fin n) : R :=
  (s.dmean i + s.de i) * (s.mean - s.e) + (s.mean + s.e) * (s.dmean i - s.de i) + s.dw i

def column (s : Recipe n R) (a b c : Fin n) (tilt : Bool) (z slope : R) (i : Fin n) :=
  (if i=c then 1 else 0) * s.value + (s.dvalue i + slope * first.arrow a b tilt z i)

def map (s : Recipe n R) (φ : R →+* S) : Recipe n S :=
  ⟨φ s.u,φ s.v,φ s.d,φ s.e,φ s.w,φ ∘ s.du,φ ∘ s.dv,φ ∘ s.dd,φ ∘ s.de,φ ∘ s.dw⟩

theorem column_map (s : Recipe n R) (φ : R →+* S) (a b c : Fin n) (t : Bool) (z l : R)
    (i : Fin n) : φ (s.column a b c t z l i) = (s.map φ).column a b c t (φ z) (φ l) i := by
  simp [column,first.arrow,Recipe.map,dvalue,dmean,value,mean,apply_ite (⇑φ)]

variable (s : Recipe n ℝ[X])

def mix (x : Dir n) := (s.u + comb s.du x) * (s.v + comb s.dv x) + (s.d + comb s.dd x)
def body (x : Dir n) :=
  (s.mix x + (s.e + comb s.de x)) * (s.mix x - (s.e + comb s.de x)) + (s.w + comb s.dw x)

@[simp] theorem mix_zero : s.mix 0 = s.mean := by simp [mix,mean,comb]
@[simp] theorem body_zero : s.body 0 = s.value := by simp [body,value,comb]

theorem first_mix : first s.mix s.dmean := by
  have h := ((first.perturb s.u s.du).mul (first.perturb s.v s.dv)).add (first.perturb s.d s.dd)
  have e (q : Col n) : comb q 0 = 0 := by simp [comb]
  simp only [e,add_zero] at h
  exact h

theorem first_body : first s.body s.dvalue := by
  have e := first.perturb s.e s.de
  have h := ((s.first_mix.add e).mul (s.first_mix.sub e)).add (first.perturb s.w s.dw)
  have z (q : Col n) : comb q 0 = 0 := by simp [comb]
  simp only [mix_zero,z,add_zero] at h
  exact h

def chart (a b c : Fin n) (tilt : Bool) (x : Dir n) :=
  C (1 + x c) * (s.body x).comp (first.action a b tilt x)

theorem first_chart (a b c : Fin n) (tilt : Bool) (slope : ℝ[X])
    (hl : derivative s.value = slope) {r : ℕ} (hd : ∀ x,(s.body x).natDegree ≤ r) :
    first (s.chart a b c tilt) (s.column a b c tilt X slope) := by
  have hz : first.action a b tilt 0 = X := by simp [first.action]
  have h := (first.weight c).mul
    (s.first_body.comp (first.affine a b tilt) hz hd)
  simp only [body_zero,hz,comp_X,hl,Pi.zero_apply,add_zero,map_one,one_mul] at h
  exact h

#print axioms column_map
#print axioms first_chart
end Recipe
end
end MF25.FullOrbit
