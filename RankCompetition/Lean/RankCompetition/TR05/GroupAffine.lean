module

public import RankCompetition.TR05.GroupBlock
public import RankCompetition.TR05.GroupPacket

/-!
In a single coefficient mode all affine secant directions are honest
tangent directions. This relates the ordinary derivative to the size
of the residual product.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Chart

variable {K Q M R I : Type*}
def Affine (E : Chart M R) : Prop :=
  ∀ x y, E.der x (y-x) = E.val y - E.val x

theorem affine_of_small {E : Chart M R} (h : ∀ l, (E.mask l).card ≤ 1) :
    E.Affine := by
  intro x y
  ext l
  rcases (h l).eq_or_lt with he|he
  · obtain ⟨i,hi⟩ := card_eq_one.mp he
    rw [E.inj (hi.trans (E.single i).symm)]
    simp
  · rw [E.inj ((card_eq_zero.mp (show (E.mask l).card = 0 by omega)).trans E.empty.symm)]
    simp

theorem singleton_affine {d : ℕ} {n : Fin d → ℕ} (p : Block.Full n) (i : Fin d) :
    (Block.chart p {i}).Affine := by
  apply affine_of_small
  intro l
  obtain ⟨h₁,h₂,h₃⟩ := Block.bij p {i} l
  change (Block.mask p {i} l).card ≤ 1
  rw [card_nbij _ h₁ h₂ h₃]
  exact (card_le_univ _).trans (by simp)

variable (E : Chart M R) (C : Chart K Q)

def standard [Fintype I] (y : I → M → ℝ) (x : I → K → ℝ) (m : I → ℝ)
    (l : R) (q : Q) := ∑ i, m i * E.tensor C (y i) (x i) l q

def changeFirst (y : I → M → ℝ) (m c : I → ℝ) (b : I) (i : I) :=
  (c i / m i) • (y b - y i)

def changeLast [DecidableEq I] (m : I → ℝ) (b : I) (z : K → ℝ) (i : I) :=
  if i=b then (m i)⁻¹ • z else 0

variable [Fintype I] [DecidableEq I]

def residual (x : I → K → ℝ) (b : I) :
    (I → ℝ) × (K → ℝ) →ₗ[ℝ] (Q → ℝ) :=
  (Fintype.linearCombination ℝ (C.val ∘ x)).comp (LinearMap.fst ℝ _ _) +
    (C.der (x b)).comp (LinearMap.snd ℝ _ _)

theorem change_line (y : I → M → ℝ) (x : I → K → ℝ) (m c : I → ℝ)
    (b : I) (z : K → ℝ) (h : E.Affine) (hm : ∀ i, m i ≠ 0) (l : R) (q : Q) :
    HasDerivAt (fun s : ℝ => E.standard C (y+s • changeFirst y m c b)
        (x+s • changeLast m b z) (m+s • c) l q)
      (E.val (y b) l * C.residual x b (c,z) q) 0 := by
  let u := changeFirst y m c b
  let v := changeLast m b z
  have hi (i : I) :
      HasDerivAt (fun s : ℝ => (m i + s * c i) * E.tensor C (y i + s • u i) (x i+s • v i) l q)
        (E.val (y b) l * (c i * C.val (x i) q) +
          (if i=b then E.val (y b) l * C.der (x b) z q else 0)) 0 := by
    have ht := (line (m i) (c i)).fun_mul (E.tensor_line C (y i) (u i) (x i) (v i) l q)
    simp only [zero_mul,zero_smul,add_zero] at ht
    convert ht using 1
    unfold touch tensor u changeFirst
    rw [map_smul,h,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    by_cases he : i = b
    · subst i
      simp [v,changeLast,Pi.smul_apply]
      field_simp [hm]
    · simp [he,v,changeLast]
      field_simp [hm]
      ring
  have hsum := HasDerivAt.fun_sum (u:=univ)
    (A:=fun i (s : ℝ) => (m i + s*c i) * E.tensor C (y i + s • u i) (x i+s • v i) l q)
    (A':=fun i => E.val (y b) l * (c i * C.val (x i) q) +
      (if i=b then E.val (y b) l * C.der (x b) z q else 0))
    (fun i _ => hi i)
  change HasDerivAt _
    (E.val (y b) l * ((∑ i, c i • C.val (x i)) + C.der (x b) z) q) 0
  rw [Pi.add_apply,Finset.sum_apply,mul_add,mul_sum]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)] at hsum
  exact hsum

end Chart
end RankCompetition.TR05.Group
