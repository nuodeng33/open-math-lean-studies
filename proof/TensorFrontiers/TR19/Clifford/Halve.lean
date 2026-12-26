module

public import TensorFrontiers.TR19.Hurwitz.Basic
public import StructureCompetition.BinaryMode.Core

/-! A real Clifford system and an elementary halving lemma for its invariant subspaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode Module
open scoped RealInnerProductSpace Classical

namespace TensorFrontiers.TR19.Clifford

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Module.End ℝ E

def Anti (P R : Op E) : Prop := P * R = -(R * P)

def Stable (V : Submodule ℝ E) (A : Op E) : Prop := ∀ x ∈ V, A x ∈ V

structure System (s : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  J : ℕ → Op E
  negSq : ∀ i, i < s → J i * J i = -1
  skew : ∀ i, i < s → ∀ x y, ⟪J i x,y⟫ = -⟪x,J i y⟫
  anti : ∀ i j, i < s → j < s → i ≠ j → Anti (J i) (J j)

variable {s : ℕ}

def Invariant (G : System s E) (V : Submodule ℝ E) : Prop := ∀ i, i < s → Stable V (G.J i)

variable {P R A B : Op E} {V : Submodule ℝ E}

theorem Anti.apply (h : Anti P R) (x : E) : P (R x) = -R (P x) := by
  change (P * R) x = _
  rw [h]
  rfl

theorem Anti.symm (h : Anti P R) : Anti R P := by
  rw [Anti,h,neg_neg]

theorem Stable.mul (ha : Stable V A) (hb : Stable V B) : Stable V (A * B) :=
  fun x hx => ha _ (hb x hx)

theorem Stable.orth (h : Stable V A) (ha : ∀ x y, ⟪A x,y⟫ = -⟪x,A y⟫) : Stable Vᗮ A := by
  intro x hx
  apply (V.mem_orthogonal _).mpr
  intro y hy
  have hv := (V.mem_orthogonal _).mp hx (A y) (h _ hy)
  rwa [ha,neg_eq_zero] at hv

theorem Stable.inf {W : Submodule ℝ E} (h₁ : Stable V A) (h₂ : Stable W A) :
    Stable (V ⊓ W) A := fun x hx => ⟨h₁ x hx.1,h₂ x hx.2⟩

def fixed (V : Submodule ℝ E) (P : Op E) : Submodule ℝ E :=
  V ⊓ LinearMap.ker (P - 1)

@[simp] theorem fixed_iff {x : E} : x ∈ fixed V P ↔ x ∈ V ∧ P x = x := by
  simp [fixed,sub_eq_zero]

theorem Stable.fixed_of_commute (ha : Stable V A) (hp : Commute P A) :
    Stable (fixed V P) A := by
  intro x hx
  obtain ⟨hx,h⟩ := fixed_iff.mp hx
  refine fixed_iff.mpr ⟨ha _ hx,?_⟩
  change (P * A) x = _
  rw [hp.eq, mul_apply_eq_comp,h]

theorem Stable.flip (hr : Stable V R) (h : Anti P R) {x : E} (hx : x ∈ fixed V P) :
    R x ∈ fixed V (-P) := by
  obtain ⟨hx,hp⟩ := fixed_iff.mp hx
  exact fixed_iff.mpr ⟨hr x hx, by rw [LinearMap.neg_apply,h.apply,hp,neg_neg]⟩

theorem fixed_equiv (hr : Stable V R) (h : Anti P R) (hR : R * R = -1) :
    Nonempty ((fixed V P) ≃ₗ[ℝ] (fixed V (-P))) := by
  have ha : Anti (-P) R := by rw [Anti,neg_mul,mul_neg,h,neg_neg]
  have he (x : E) : R (R x) = -x := by
    change (R * R) x = _
    rw [hR]
    rfl
  refine ⟨{ toFun := fun x => ⟨R x,hr.flip h x.property⟩
            invFun := fun y => ⟨-R y, (fixed V P).neg_mem (by
              simpa only [neg_neg] using hr.flip ha y.property)⟩
            left_inv := fun x => Subtype.ext (show -R (R x) = x.val by rw [he,neg_neg])
            right_inv := fun x => Subtype.ext (show R (-R x) = x.val by rw [map_neg,he,neg_neg])
            map_add' := fun x y => Subtype.ext (map_add R x.val y.val)
            map_smul' := fun a x => Subtype.ext (map_smul R a x.val) }⟩

theorem fixed_span (hp : Stable V P) (hP : P * P = 1) :
    fixed V P ⊔ fixed V (-P) = V := by
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  intro x hx
  have hpx := hp x hx
  have he : P (P x) = x := by
    change (P * P) x = _
    rw [hP]
    rfl
  refine Submodule.mem_sup.mpr ⟨(1/2:ℝ) • (x + P x),fixed_iff.mpr ⟨V.smul_mem _ (V.add_mem hx hpx),?_⟩,
    (1/2:ℝ) • (x - P x),fixed_iff.mpr ⟨V.smul_mem _ (V.sub_mem hx hpx),?_⟩,?_⟩
  · rw [map_smul,map_add,he,add_comm]
  · rw [LinearMap.neg_apply,map_smul,map_sub,he]
    module
  · module

theorem fixed_rank [FiniteDimensional ℝ E] (hp : Stable V P) (hr : Stable V R)
    (hP : P * P = 1) (h : Anti P R) (hR : R * R = -1) :
    finrank ℝ V = 2 * finrank ℝ (fixed V P) := by
  have hi : fixed V P ⊓ fixed V (-P) = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have he := (fixed_iff.mp (Submodule.mem_inf.mp hx).1).2
    have hn := (fixed_iff.mp (Submodule.mem_inf.mp hx).2).2
    rw [LinearMap.neg_apply, he] at hn
    have hz : (2:ℝ) • x = 0 := by rw [two_smul]; exact neg_eq_iff_add_eq_zero.mp hn
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  obtain ⟨e⟩ := fixed_equiv hr h hR
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (fixed V P) (fixed V (-P))
  rw [hi, fixed_span hp hP, ← e.finrank_eq] at hsum
  simpa [two_mul] using hsum

end TensorFrontiers.TR19.Clifford
