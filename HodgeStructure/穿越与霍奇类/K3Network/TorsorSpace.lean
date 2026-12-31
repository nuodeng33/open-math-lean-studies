import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Field.ZMod

namespace TorsorSpace

variable {p : ℕ}
variable {I J Γ G : Type} [Group Γ] [Group G]

abbrev Block (p : ℕ) (I J : Type) := J → I → ZMod p

structure Data (p : ℕ) (I J Γ G : Type) [Group Γ] [Group G] where
  rho : Γ →* G
  action : G →* Module.End (ZMod p) (I → ZMod p)
  c : Γ → Block p I J
  cocycle : ∀ g h j, c (g*h) j = c g j + action (rho g) (c h j)

variable (D : Data p I J Γ G)

theorem identity (j : J) : D.c 1 j = 0 := by
  have h := D.cocycle 1 1 j
  simp at h
  exact h

theorem move (g h : Γ) (hh : D.rho h = 1) (j : J) :
    D.c (g*h*g⁻¹) j = D.action (D.rho g) (D.c h j) := by
  have hi := D.cocycle g g⁻¹ j
  rw [mul_inv_cancel, identity] at hi
  rw [D.cocycle, D.cocycle, map_mul, hh, mul_one, add_right_comm, ← hi, zero_add]

theorem iterate (g : Γ) (hg : D.rho g = 1) (n : ℕ) :
    D.c (g^n) = n • D.c g := by
  induction n with
  | zero => ext j i; simp [identity]
  | succ n ih =>
    funext j
    rw [pow_succ, D.cocycle, ih, map_pow, hg, one_pow, map_one, one_apply_eq_self,
      succ_nsmul]
    rfl

variable [Fact p.Prime]

def kernelTranslations : Submodule (ZMod p) (Block p I J) where
  carrier := {x | ∃ g, D.rho g = 1 ∧ D.c g = x}
  add_mem' := by
    rintro x y ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
    refine ⟨g*h, by rw [map_mul,hg,hh,mul_one], ?_⟩
    funext j
    rw [D.cocycle, hg, map_one, one_apply_eq_self]
    rfl
  zero_mem' := ⟨1, map_one _, funext (identity D)⟩
  smul_mem' := by
    rintro a x ⟨g,hg,rfl⟩
    refine ⟨g^a.val, by rw [map_pow,hg,one_pow], ?_⟩
    rw [iterate D g hg, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]

theorem difference (g h : Γ) (he : D.rho g = D.rho h) :
    D.c g - D.c h ∈ kernelTranslations D := by
  refine ⟨g*h⁻¹, by rw [map_mul, map_inv, he, mul_inv_cancel], ?_⟩
  have h0 : D.c (g*h⁻¹) + D.c h = D.c g := by
    funext j
    have h1 := D.cocycle (g*h⁻¹) h j
    rw [inv_mul_cancel_right, map_mul, map_inv, he, mul_inv_cancel,
      map_one, one_apply_eq_self] at h1
    exact h1.symm
  exact eq_sub_of_add_eq h0

theorem conjugate (g : Γ) (v : Block p I J) (hv : v ∈ kernelTranslations D) :
    (fun j => D.action (D.rho g) (v j)) ∈ kernelTranslations D := by
  obtain ⟨h,hh,rfl⟩ := hv
  exact ⟨g*h*g⁻¹, by rw [map_mul, map_mul, map_inv, hh, mul_one, mul_inv_cancel],
    funext (move D g h hh)⟩

variable [DecidableEq I]

def MatrixUnits : Prop :=
  ∀ i l : I, ∃ (s : Finset Γ) (a : Γ → ZMod p), ∀ v : I → ZMod p,
    ∑ g ∈ s, a g • D.action (D.rho g) v = Pi.single l (v i)

theorem rowMove (hm : MatrixUnits D) (v : Block p I J)
    (hv : v ∈ kernelTranslations D) (i l : I) :
    (fun j => Pi.single l (v j i)) ∈ kernelTranslations D := by
  obtain ⟨s,a,h⟩ := hm i l
  have h1 : (∑ g ∈ s, a g • (fun j => D.action (D.rho g) (v j))) ∈
      kernelTranslations D :=
    Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (conjugate D g v hv)
  have h2 : (∑ g ∈ s, a g • (fun j => D.action (D.rho g) (v j))) =
      (fun j => Pi.single l (v j i)) := by
    funext j
    rw [Finset.sum_apply]
    exact h (v j)
  exact h2 ▸ h1

def row (i : I) : Block p I J →ₗ[ZMod p] (J → ZMod p) where
  toFun v j := v j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [Fintype I]

theorem rowFull (hm : MatrixUnits D) (i : I)
    (h : (kernelTranslations D).map (row i) = ⊤) :
    kernelTranslations D = ⊤ := by
  apply top_unique
  intro v _
  have h1 (l : I) : (fun j => Pi.single l (v j l)) ∈ kernelTranslations D := by
    have h2 : row l v ∈ (kernelTranslations D).map (row i) := by rw [h]; exact Submodule.mem_top
    obtain ⟨w,hw,he⟩ := h2
    have h3 : ((fun j => Pi.single l (w j i)) : Block p I J) = (fun j => Pi.single l (v j l)) := by
      funext j
      exact congrArg (Pi.single l) (congrFun he j)
    exact h3 ▸ rowMove D hm w hw i l
  have h4 : ∑ l, ((fun j => Pi.single l (v j l)) : Block p I J) = v := by
    funext j k
    simp [Finset.sum_apply, Pi.single_apply]
  exact h4 ▸ Submodule.sum_mem _ (fun l _ => h1 l)

variable [Fintype J]

def mix (a : J → ZMod p) (v : Block p I J) : I → ZMod p :=
  ∑ j, a j • v j

omit [DecidableEq I] [Fintype I] in
theorem mix_add (a : J → ZMod p) (g h : Γ) :
    mix a (D.c (g*h)) = mix a (D.c g) + D.action (D.rho g) (mix a (D.c h)) := by
  simp [mix, D.cocycle, smul_add, Finset.sum_add_distrib]

def Independent : Prop :=
  ∀ (a : J → ZMod p) (v : I → ZMod p),
  (∀ g : Γ, mix a (D.c g) = v - D.action (D.rho g) v) → a = 0

def Descends (a : J → ZMod p) : Prop :=
  ∀ g h : Γ, D.rho g = D.rho h → mix a (D.c g) = mix a (D.c h)

theorem defect [Nonempty I] (hm : MatrixUnits D)
    (h : kernelTranslations D ≠ ⊤) :
    ∃ a : J → ZMod p, a ≠ 0 ∧ Descends D a := by
  classical
  let i := Classical.arbitrary I
  have h1 : (kernelTranslations D).map (row i) < ⊤ :=
    lt_top_iff_ne_top.mpr (fun h0 => h (rowFull D hm i h0))
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_lt_top (K := ZMod p) (V := J → ZMod p) ((kernelTranslations D).map (row i)) h1
  let a : J → ZMod p := fun j => f (Pi.single j 1)
  have hx (v : J → ZMod p) : f v = ∑ j, a j * v j := by
    have ht : ∑ j, v j • (Pi.single j 1 : J → ZMod p) = v := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    calc
      f v = f (∑ j, v j • (Pi.single j 1 : J → ZMod p)) := congrArg f ht.symm
      _ = _ := by simp [a, map_sum, mul_comm]
  refine ⟨a, ?_, ?_⟩
  · intro hz
    apply hf
    ext v
    simp [hx, hz]
  · intro g h he
    funext l
    have ht := rowMove D hm _ (difference D g h he) l i
    have hz : f (row l (D.c g-D.c h)) = 0 := by
      apply hk
      refine ⟨_,ht,?_⟩
      funext k
      simp [row]
    rw [hx] at hz
    apply sub_eq_zero.mp
    simpa [mix, row, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib] using hz

theorem full [Nonempty I] (hm : MatrixUnits D) (hi : Independent D)
    (hd : ∀ a, Descends D a →
      ∃ v, ∀ g : Γ, mix a (D.c g) = v - D.action (D.rho g) v) :
    ∀ v : Block p I J, ∃ g : Γ, D.rho g = 1 ∧ D.c g = v := by
  have h : kernelTranslations D = ⊤ := by
    by_contra h0
    obtain ⟨a,ha,hd0⟩ := defect D hm h0
    obtain ⟨v,hv⟩ := hd a hd0
    exact ha (hi a v hv)
  intro v
  change v ∈ kernelTranslations D
  rw [h]
  exact Submodule.mem_top

end TorsorSpace
