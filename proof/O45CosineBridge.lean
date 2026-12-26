module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Palomar.O45
noncomputable section
abbrev Plane := ℝ × ℝ
def dot (u v : Plane) := u.1*v.1+u.2*v.2
def axes : Fin 4 → Plane := ![(1,0),(-1,0),(0,1),(0,-1)]
def Raw {ι : Type} (ε : ℝ) (D : ι → Plane) : Prop :=
 ∃ f : Fin 4 → ι, Function.Injective f ∧ ∀ i, 1-ε ≤ dot (axes i) (D (f i))
def Cos {ι : Type} (ε : ℝ) (D : ι → Plane) : Prop :=
 ∃ f : Fin 4 → ι, Function.Injective f ∧ ∀ i, D (f i) ≠ 0 ∧
   1-ε ≤ dot (axes i) (D (f i)) / Real.sqrt (dot (D (f i)) (D (f i)))
theorem unit_cos {ι : Type} (ε : ℝ) (D : ι → Plane) (hu : ∀ j, dot (D j) (D j)=1) :
 Raw ε D ↔ Cos ε D := by
 have nz (j:ι) : D j ≠ 0 := by
   intro hz
   have h:=hu j
   rw [hz] at h
   norm_num [dot] at h
 constructor
 · rintro ⟨f,hf,h⟩
   exact ⟨f,hf,fun i=>⟨nz _,by simpa only [hu,Real.sqrt_one,div_one] using h i⟩⟩
 · rintro ⟨f,hf,h⟩
   exact ⟨f,hf,fun i=>by simpa only [hu,Real.sqrt_one,div_one] using (h i).2⟩
theorem zero_not_cos {ι : Type} (ε : ℝ) : ¬ Cos ε (fun _:ι=>(0:Plane)) := by
 rintro ⟨f,_,h⟩
 exact (h 0).1 rfl
abbrev Wcol (w₁ w₂:ℝ) (i:Fin 2) := if i=0 then w₁ else w₂
def ScalarCos {ι : Type} (ε w₁ w₂:ℝ) (D:ι→ℝ) : Prop :=
 ∃ f : {i:Fin 2 // Wcol w₁ w₂ i ≠ 0} → ι, Function.Injective f ∧
 ∀ i, D (f i) ≠ 0 ∧ 1-ε ≤ ((Wcol w₁ w₂ i)/|Wcol w₁ w₂ i|)*(D (f i)/|D (f i)|)
theorem raw_to_scalar_cos {ι:Type} {ε w₁ w₂:ℝ} (hε:ε<1) (D:ι→ℝ)
 (hD:∀ j, |D j|≤1)
 (h:∃ f:{i:Fin 2 // Wcol w₁ w₂ i ≠ 0}→ι, Function.Injective f ∧
        ∀ i : {i:Fin 2 // Wcol w₁ w₂ i ≠ 0}, 1-ε ≤ (Wcol w₁ w₂ i/|Wcol w₁ w₂ i|)*D (f i)) :
 ScalarCos ε w₁ w₂ D := by
 rcases h with ⟨f,hinj,hf⟩
 refine ⟨f,hinj,fun i=>?_⟩
 have hp : 0<1-ε := sub_pos.mpr hε
 have hz : D (f i)≠0 := by
   intro he
   have hh:=hf i
   rw [he,mul_zero] at hh
   exact (not_lt_of_ge hh) hp
 refine ⟨hz,?_⟩
 rw [←mul_div_assoc]
 exact (le_div_iff₀ (abs_pos.mpr hz)).mpr ((mul_le_of_le_one_right hp.le (hD _)).trans (hf i))
theorem padded_not_scalar_cos {ε w₁ w₂ s:ℝ} (h₁:w₁≠0)(h₂:w₂≠0) :
 ¬ScalarCos ε w₁ w₂ (fun i:Fin 3=>if i=0 then s else 0) := by
 rintro ⟨f,hf,h⟩
 let a : {i:Fin 2 // Wcol w₁ w₂ i ≠ 0} := ⟨0,by simpa [Wcol] using h₁⟩
 let b : {i:Fin 2 // Wcol w₁ w₂ i ≠ 0} := ⟨1,by simpa [Wcol] using h₂⟩
 have onlyZero (i) : f i = 0 := by
   by_contra hn
   exact (h i).1 (by simp [hn])
 have eq := congrArg Subtype.val (hf ((onlyZero a).trans (onlyZero b).symm))
 exact (by decide : (0:Fin 2)≠1) eq
#print axioms unit_cos
#print axioms zero_not_cos
#print axioms raw_to_scalar_cos
#print axioms padded_not_scalar_cos
end
end Palomar.O45
