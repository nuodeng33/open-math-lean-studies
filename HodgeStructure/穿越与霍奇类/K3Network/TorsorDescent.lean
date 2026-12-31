import TorsorSpace
import Mathlib.Tactic.Abel

namespace TorsorSpace

variable {p : ℕ} [Fact p.Prime] {I J Γ G : Type} [Group Γ] [Group G]
    [Fintype J] (D : Data p I J Γ G)

theorem central_descent (h2 : (2 : ZMod p) ≠ 0) (z : Γ)
    (hc : ∀ g : Γ, Commute (D.rho z) (D.rho g))
    (hz : ∀ v, D.action (D.rho z) v = -v)
    (a : J → ZMod p) (hd : Descends D a) :
    ∃ v, ∀ g : Γ, mix a (D.c g) = v - D.action (D.rho g) v := by
  refine ⟨(2 : ZMod p)⁻¹ • mix a (D.c z), ?_⟩
  intro g
  have h1 := hd (z*g) (g*z) (by rw [map_mul,map_mul]; exact (hc g).eq)
  rw [mix_add,mix_add,hz] at h1
  have h2' : mix a (D.c z) - D.action (D.rho g) (mix a (D.c z)) =
      (2 : ZMod p) • mix a (D.c g) := by
    rw [two_smul]
    calc
      _ = (mix a (D.c z) + -mix a (D.c g)) - D.action (D.rho g) (mix a (D.c z)) +
            mix a (D.c g) := by abel
      _ = _ := by rw [h1]; abel
  rw [map_smul, ← smul_sub, h2', inv_smul_smul₀ h2]

theorem odd_full [Nonempty I] [Fintype I] [DecidableEq I]
    (hm : MatrixUnits D) (hi : Independent D)
    (h2 : (2 : ZMod p) ≠ 0) (z : Γ)
    (hc : ∀ g : Γ, Commute (D.rho z) (D.rho g))
    (hz : ∀ v, D.action (D.rho z) v = -v) :
    ∀ v : Block p I J, ∃ g : Γ, D.rho g = 1 ∧ D.c g = v :=
  full D hm hi (central_descent D h2 z hc hz)

def equalizer (a : J → ZMod p) (v : I → ZMod p) : Subgroup Γ where
  carrier := {g | mix a (D.c g) = v - D.action (D.rho g) v}
  mul_mem' := by
    intro g h hg hh
    change mix a (D.c g) = _ at hg
    change mix a (D.c h) = _ at hh
    change mix a (D.c (g*h)) = _
    rw [mix_add, hg, hh, map_sub, map_mul, map_mul, mul_apply_eq_comp]
    abel
  one_mem' := by
    change mix a (D.c 1) = _
    simp [mix, identity]
  inv_mem' := by
    intro g hg
    change mix a (D.c g) = _ at hg
    have h1 := mix_add D a g⁻¹ g
    rw [inv_mul_cancel, hg, map_sub, ← mul_apply_eq_comp,
      ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_apply_eq_self] at h1
    have h2 : mix a (D.c 1) = 0 := by simp [mix, identity]
    rw [h2] at h1
    change mix a (D.c g⁻¹) = _
    calc
      _ = 0 - (D.action (D.rho g⁻¹) v - v) := eq_sub_of_add_eq h1.symm
      _ = _ := by abel

theorem square_zero (a : J → ZMod p) (g : Γ)
    (hs : D.action (D.rho g) (mix a (D.c g)) = - mix a (D.c g)) :
    mix a (D.c (g*g)) = 0 := by
  rw [mix_add,hs,add_neg_cancel]

theorem kernel_descent (a : J → ZMod p) (hd : Descends D a)
    (g : Γ) (hg : D.rho g = 1) :
    mix a (D.c g) = 0 := by
  rw [hd g 1 (by rw [hg,map_one])]
  simp [mix, identity]

structure LocalSystem where
  basisLoops : I → Γ
  meridians : Set Γ
  gen : Subgroup.closure
      (Set.range basisLoops ∪ {g | D.rho g = 1} ∪
      ((fun g : Γ => g*g) '' meridians)) = ⊤
  localClasses : ∀ (a : J → ZMod p) (g : Γ), g ∈ meridians →
    D.action (D.rho g) (mix a (D.c g)) = -mix a (D.c g)
  unipotent : ∀ (g : Γ), g ∈ meridians → ∀ v,
    D.action (D.rho (g*g)) v = v
  axis : I → I → ZMod p
  pairing : I → (I → ZMod p) → ZMod p
  perfect : ∀ b : I → ZMod p, ∃ v, ∀ i, pairing i v = b i
  localBasis : ∀ (a : J → ZMod p) (i : I),
    ∃ b : ZMod p, mix a (D.c (basisLoops i)) = b • axis i
  exchange : ∀ i v, v - D.action (D.rho (basisLoops i)) v = pairing i v • axis i

theorem parabolic_descent (S : LocalSystem D) (a : J → ZMod p)
    (hd : Descends D a) :
    ∃ v, ∀ g : Γ, mix a (D.c g) = v - D.action (D.rho g) v := by
  choose b h using S.localBasis a
  obtain ⟨v,hv⟩ := S.perfect b
  refine ⟨v,?_⟩
  have he : (⊤ : Subgroup Γ) ≤ equalizer D a v := by
    rw [← S.gen]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    change mix a (D.c g) = v - D.action (D.rho g) v
    rcases hg with ((⟨i,rfl⟩|hk)|⟨x,hx,rfl⟩)
    · rw [h, S.exchange, hv]
    · change D.rho g = 1 at hk
      rw [kernel_descent D a hd g hk,hk,map_one,one_apply_eq_self,sub_self]
    · rw [square_zero D a x (S.localClasses a x hx), S.unipotent x hx, sub_self]
  exact fun g => he (Subgroup.mem_top g)

theorem parabolic_full [Nonempty I] [Fintype I] [DecidableEq I]
    (hm : MatrixUnits D) (hi : Independent D) (S : LocalSystem D) :
    ∀ v : Block p I J, ∃ g : Γ, D.rho g = 1 ∧ D.c g = v :=
  full D hm hi (parabolic_descent D S)

end TorsorSpace
