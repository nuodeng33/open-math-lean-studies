import MAISO4CapProgram
import MAISO4StationaryCandidates
import MAISO4Algebraic

/-! # The v1 two-stage stationary value and critical cap selector
Run a sign projection in z, retain all local-minimum values and take
the least. With this z as a parameter, project again in c, selecting the
least feasible c. The selector does not use a compactness oracle, a chosen
optimizer, or the frontier itself. The final theorem also identifies the
original squared-cap projection interval. -/
open scoped BigOperators Classical Topology
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
namespace MAIS.O4.Select
noncomputable section
variable {ι : Type} {m n : ℕ}

open O4FirstCap Rank Set
variable {s z c : ℝ}

def caps (n m : ℕ) (s z : ℝ) :=
  finiteValues (critical n m (some false) none (some true)).eliminate
    (fun i : Bool => if i then z else s)

theorem caps_iff (hm : n ≤ m) (hs : 0 ≤ s) (hu : s < 1) (hz : z = frontier m n s 1)
    (c : ℝ) :
    c ∈ caps n m s z ↔ IsLeast (meeting m n s) c := by
  let x := fun i : Bool => if i then z else s
  refine finiteExtract (critical n m (some false) none (some true)) x
    (fun y => IsLeast (meeting m n s) y) ?_ ?_ c
  · intro y
    exact critical_iff hm (fun i => Option.elim i y x) (s:=some false)
      (z:=some true) hs hu hz none
  · have h : {y | IsLeast (meeting m n s) y}.Subsingleton := fun _ ha _ hb =>
      IsLeast.unique ha hb
    exact h.countable

theorem loss_algebraic (n m : ℕ) (ha : IsAlgebraic ℚ s) (hz : z ∈ candidates n m s) :
    IsAlgebraic ℚ z :=
  algebraic_finiteValues (valueTest n m (some ()) none).eliminate (fun _ : Unit => s)
    (fun _ => ha) hz

theorem cap_algebraic (n m : ℕ) (ha : IsAlgebraic ℚ s) (hb : IsAlgebraic ℚ z)
    (hc : c ∈ caps n m s z) : IsAlgebraic ℚ c :=
  algebraic_finiteValues (critical n m (some false) none (some true)).eliminate
    (fun i : Bool => if i then z else s) (by rintro (_|_); exact ha; exact hb) hc

def projection (n m : ℕ) (s z : ℝ) : Set ℝ :=
  {h | h ∈ Icc (0:ℝ) 1 ∧ ∃ W : Net n m, ∃ b : X m, stressEq s W b ∧ tiedRisk s W b = z ∧
      ∀ i j, i ≠ j → ((W.transpose * W) i j)^2 ≤ h * (W.transpose * W) i i * (W.transpose * W) j j}

theorem projection_eq (hm : n ≤ m) (hs : 0 ≤ s) (hu : s < 1)
    (hd : IsLeast (meeting m n s) c) :
    projection n m s (frontier m n s 1) = Icc (c^2) 1 := by
  have hc := hd.1.1.1
  ext h
  constructor
  · rintro ⟨⟨hn,hl⟩,W,b,_,hz,hg⟩
    have hr : Real.sqrt h ≤ 1 := (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using hl⟩)
    have hg' : gramCap W (Real.sqrt h) :=
      (gram_squared (Real.sqrt_nonneg _) _).mpr (by rw [Real.sq_sqrt hn]; exact hg)
    have hmem : Real.sqrt h ∈ meeting m n s := by
      refine ⟨⟨Real.sqrt_nonneg _,hr⟩,le_antisymm ((cap_lower hg' b).trans_eq hz) ?_⟩
      exact frontier_antitone hm hs hu.le (Real.sqrt_nonneg _) hr
    exact ⟨(pow_le_pow_left₀ hc (hd.2 hmem) 2).trans_eq (Real.sq_sqrt hn),hl⟩
  · rintro ⟨hh,hu'⟩
    obtain ⟨W,b,hcap,he⟩ := attainment n m hs hu hc hd.1.1.2
    have hz := he.trans hd.1.2
    have ho : optimum s 1 W b := ⟨unrestricted _,hz⟩
    refine ⟨⟨(sq_nonneg _).trans hh,hu'⟩,W,b,
      ⟨matrix_stationary hs hu.le ho,bias_stationary hs hu.le ho⟩,hz,?_⟩
    intro i j hij
    exact ((gram_squared hc _).mp hcap i j hij).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (gram_nonneg W i)) (gram_nonneg W j))

theorem selector (hm : n ≤ m) (hs : 0 ≤ s) (hu : s < 1) (ha : IsAlgebraic ℚ s) :
    (∀ y ∈ candidates n m s, IsAlgebraic ℚ y ∧
      ∃ W : Net n m, ∃ b : X m, stressEq s W b ∧ tiedRisk s W b = y) ∧
    ∃ z c, IsLeast (↑(candidates n m s) : Set ℝ) z ∧ z = frontier m n s 1 ∧
      caps n m s z = {c} ∧ IsLeast (meeting m n s) c ∧
      IsAlgebraic ℚ z ∧ IsAlgebraic ℚ c ∧ projection n m s z = Icc (c^2) 1 := by
  refine ⟨fun y hy => ⟨loss_algebraic n m ha hy,stationary_witness hs hu.le hy⟩,?_⟩
  obtain ⟨d,hd⟩ := critical_exists hm hs hu
  have hz := least_loss n m hs hu
  have halg := loss_algebraic n m ha hz.1
  refine ⟨_,d,hz,rfl,?_,hd,halg,cap_algebraic n m ha halg
    ((caps_iff hm hs hu rfl d).mpr hd),projection_eq hm hs hu hd⟩
  ext e
  rw [caps_iff hm hs hu rfl,Finset.mem_singleton]
  exact ⟨fun h => h.unique hd,fun h => h.symm ▸ hd⟩

#print axioms caps_iff
#print axioms projection_eq
#print axioms selector

end
end MAIS.O4.Select
