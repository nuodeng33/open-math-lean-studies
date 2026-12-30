import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Finiteness.Basic

namespace TangentRoots

variable {V A : Type*} [AddCommGroup V] [AddCommGroup A]

/-- No odd torsion. The quotient by a two-local realization module has this property. -/
def ClearOdd (A : Type*) [AddCommGroup A] : Prop :=
  ∀ (k : ℤ) (x : A), k % 2 = 1 → k • x = 0 → x = 0

abbrev Form (V A : Type*) [AddCommGroup V] [AddCommGroup A] :=
  V →ₗ[ℤ] V →ₗ[ℤ] A

def Active (b : Form V ℤ) (d : V) : Prop := ∃ y, b d y % 2 = 1
def Symmetric (b : Form V A) : Prop := ∀ x y, b x y = b y x

def ZeroOnPlane (b : Form V ℤ) (s : Form V A) (d : V) : Prop :=
  ∀ y, b d y = 0 → s d y = 0

/-- Every active residue has an integral lift whose orthogonal products vanish. -/
def Roots (b : Form V ℤ) (s : Form V A) : Prop :=
  ∀ d, Active b d → ∃ v, ZeroOnPlane b s (d + (2 : ℤ) • v)

variable {b : Form V ℤ} {s : Form V A}

theorem change_reading (b : Form V ℤ) (d v y : V) :
    b (d + (2 : ℤ) • v) y % 2 = b d y % 2 := by
  rw [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,zsmul_eq_mul,Int.cast_id]
  omega

theorem common_reading {x y : V} (hx : Active b x) (hy : Active b y) :
    ∃ z, b x z % 2 = 1 ∧ b y z % 2 = 1 := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  by_cases h₁ : b y u % 2 = 1
  · exact ⟨u,hu,h₁⟩
  by_cases h₂ : b x v % 2 = 1
  · exact ⟨v,h₂,hv⟩
  refine ⟨u+v,?_⟩
  rw [map_add,map_add]
  omega

theorem comparison {d : V} (hz : ZeroOnPlane b s d) (w y : V) :
    (b d w) • s d y = (b d y) • s d w := by
  apply sub_eq_zero.mp
  rw [← map_smul, ← map_smul, ← map_sub]
  apply hz
  rw [map_sub,map_smul,map_smul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id,
    mul_comm,sub_self]

theorem pass_zero {d w : V} (ha : ClearOdd A) (hs : Symmetric s)
    (hz : ZeroOnPlane b s d) (hw : s w = 0) (h : b d w % 2 = 1) : s d = 0 := by
  apply LinearMap.ext
  intro y
  apply ha (b d w) _ h
  rw [comparison hz w y,hs d w,hw,LinearMap.zero_apply,smul_zero]

theorem all_roots_zero (ha : ClearOdd A) (hb : Symmetric b) (hs : Symmetric s)
    (hr : Roots b s) {e : V} (he : Active b e) (h₀ : s e = 0)
    {d : V} (hd : Active b d) (hz : ZeroOnPlane b s d) : s d = 0 := by
  obtain ⟨w,hw₁,hw₂⟩ := common_reading he hd
  have hw : Active b w := ⟨e, by rw [hb w e,hw₁]⟩
  obtain ⟨v,hv⟩ := hr w hw
  have hv₁ : b (w + (2 : ℤ) • v) e % 2 = 1 := by
    rw [change_reading,hb w e,hw₁]
  have hv₂ : b d (w + (2 : ℤ) • v) % 2 = 1 := by
    rw [hb,change_reading,hb w d,hw₂]
  exact pass_zero ha hs hz (pass_zero ha hs hv h₀ hv₁) hv₂

theorem even_image (ha : ClearOdd A) (hb : Symmetric b) (hs : Symmetric s)
    (hr : Roots b s) {e : V} (he : Active b e) (h₀ : s e = 0) (x : V) :
    ∃ y : V, s x = (2 : ℤ) • s y := by
  have active_case : ∀ d, Active b d → ∃ v : V, s d = (2 : ℤ) • s v := by
    intro d hd
    obtain ⟨v,hv⟩ := hr d hd
    obtain ⟨w,hw⟩ := hd
    have hd' : Active b (d + (2 : ℤ) • v) := ⟨w,by rw [change_reading,hw]⟩
    have h := all_roots_zero ha hb hs hr he h₀ hd' hv
    rw [map_add,map_smul] at h
    exact ⟨-v, by rw [map_neg,smul_neg]; exact eq_neg_of_add_eq_zero_left h⟩
  by_cases h : Active b x
  · exact active_case x h
  obtain ⟨w,hw⟩ := he
  have hn : b x w % 2 ≠ 1 := fun h' => h ⟨w,h'⟩
  have hx : Active b (x + e) := ⟨w,by rw [map_add,LinearMap.add_apply]; omega⟩
  obtain ⟨y,hy⟩ := active_case _ hx
  rw [map_add,h₀,add_zero] at hy
  exact ⟨y,hy⟩

end TangentRoots
