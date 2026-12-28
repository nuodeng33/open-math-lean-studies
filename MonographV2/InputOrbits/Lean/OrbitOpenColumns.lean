import OrbitOpenAffine
import OrbitRuns

/-! Column calculus for families with polynomial readouts. -/
namespace MF25.FullOrbit
open Polynomial StructureCompetition.PrefixFamilies Filter Topology
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ}

abbrev Dir (n : ℕ) := Fin n → ℝ
abbrev Col (n : ℕ) := Fin n → ℝ[X]

def first (f : Dir n → ℝ[X]) (p : Col n) : Prop := Jet f (comb p)
namespace first
variable {f g : Dir n → ℝ[X]} {p q : Col n}

theorem perturb (z : ℝ[X]) (c : Col n) :
    first (fun v => z + comb c v) c :=
  Jet.perturb z c

theorem add (hf : first f p) (hg : first g q) :
    first (fun v => f v + g v) (fun i => p i + q i) := by
  have h := Jet.add hf hg
  unfold first comb
  simpa only [comb,mul_add,Finset.sum_add_distrib] using h

theorem sub (hf : first f p) (hg : first g q) :
    first (fun v => f v - g v) (fun i => p i - q i) := by
  have h := Jet.sub hf hg
  unfold first comb
  simpa only [comb,mul_sub,Finset.sum_sub_distrib] using h

theorem mul (hf : first f p) (hg : first g q) :
    first (fun v => f v * g v) (fun i => p i * g 0 + f 0 * q i) := by
  unfold first
  have h := Jet.mul hf hg
  convert h using 1
  funext v
  rw [comb,comb,comb,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem comp (hf : first f p) (hg : first g q) (hz : g 0 = X)
    {r : ℕ} (hd : ∀ x, (f x).natDegree ≤ r) :
    first (fun x => (f x).comp (g x)) (fun i => p i + derivative (f 0) * q i) := by
  unfold first
  have h := Jet.comp hf hg hz hd
  convert h using 1
  funext v
  rw [comb,comb,comb,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem weight (a : Fin n) :
    first (fun x => C (1+x a)) (fun i => if i=a then 1 else 0) := by
  have he : comb (fun i => if i=a then 1 else 0) = fun v => C (v a) := by
    funext v
    simp [comb,mul_ite]
  unfold first
  rw [he]
  simpa only [map_add,map_one,zero_add] using (Jet.const 1).add (Jet.coord a)

def action (a b : Fin n) (tilt : Bool) (x : Dir n) : ℝ[X] :=
  C (if tilt then 1+x a else 1) * X + C (x b)

def arrow {R : Type} [CommRing R] (a b : Fin n) (tilt : Bool) (z : R) (i : Fin n) : R :=
  (if tilt then if i=a then z else 0 else 0) + (if i=b then 1 else 0)

theorem affine (a b : Fin n) (tilt : Bool) :
    first (action a b tilt) (arrow a b tilt X) := by
  unfold first action comb arrow
  cases tilt
  · simpa [mul_ite] using Jet.shift b
  · simpa [mul_add,Finset.sum_add_distrib,mul_ite] using Jet.affine a b

end first

#print axioms first.comp
#print axioms first.affine
end
end MF25.FullOrbit
