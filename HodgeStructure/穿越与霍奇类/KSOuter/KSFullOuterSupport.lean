import KSFullOuterAmbient

namespace KSOuter
open KSSeed
open scoped Matrix
noncomputable section

structure Shape (I B : Type*) [Fintype B] [DecidableEq B] where
  chart : Frame B
  free : B → Bool
  label : I ↪ B
  valid : ∀ i, free (label i)=true

namespace Shape
variable {I B : Type*} [Fintype B] [DecidableEq B] (S : Shape I B)

def mask {X : Type*} [Zero X] (x : B → X) (i : B) : X := if S.free i then x i else 0

theorem maskAdd {X : Type*} [AddMonoid X] (x y : B → X) :
    S.mask (x+y) = S.mask x+S.mask y := by
  funext i
  by_cases h : S.free i <;> simp [mask,h]

theorem maskEmbed (v : Lattice B) : S.mask (embed v) = embed (S.mask v) := by
  funext j
  by_cases h : S.free j
  · simp [mask,h,embed]
  simp [mask,h,embed,displacement]
  rfl

def onSupport (t z : Ambient B) : Prop :=
  ∀ j, S.free j = false → applyRows S.chart.rows (z-t) j = 0

def admissible (a : Lattice B) : Prop :=
  ∀ j, S.free j = false → latticeRows S.chart.rows a j = 0

def parameter (t x : Ambient B) := t + applyRows S.chart.reverse (S.mask x)
def shifted (a : Lattice B) := latticeRows S.chart.reverse (S.mask a)

theorem inSupport (t x : Ambient B) : S.onSupport t (S.parameter t x) := by
  intro j p
  rw [parameter,add_sub_cancel_left,S.chart.right,Pi.smul_apply]
  simp [mask,p]

theorem allSupport {t z : Ambient B} (e : S.onSupport t z) : ∃ x, S.parameter t x = z := by
  let x := (S.chart.n:ℂ)⁻¹ • applyRows S.chart.rows (z-t)
  have v : S.mask x = x := by
    funext i
    by_cases h : S.free i
    · simp [mask,h]
    simp only [mask,ite_eq_right h,x,Pi.smul_apply,e i (Bool.eq_false_of_not_eq_true h),smul_zero]
  have p : (S.chart.n:ℂ) ≠ 0 := by exact_mod_cast S.chart.hn.ne'
  refine ⟨x,?_⟩
  rw [parameter,v]
  unfold x
  rw [map_smul,S.chart.left,inv_smul_smul₀ p,add_sub_cancel]

theorem inLattice (a : Lattice B) : S.admissible (S.shifted a) := by
  intro j p
  rw [shifted,S.chart.rightZ,Pi.smul_apply]
  simp [mask,p]

theorem labelShift (a : Lattice B) (i : I) :
    latticeRows S.chart.rows (S.shifted a) (S.label i) = S.chart.n • a (S.label i) := by
  rw [shifted,S.chart.rightZ,Pi.smul_apply]
  simp [mask,S.valid]

theorem labelValue (x t : Ambient B) (i : I) :
    applyRows S.chart.rows (S.parameter t x) (S.label i) =
      applyRows S.chart.rows t (S.label i)+(S.chart.n:ℂ) • x (S.label i) := by
  rw [parameter,map_add,S.chart.right,Pi.add_apply,Pi.smul_apply]
  simp [mask,S.valid]

theorem atShift (x t : Ambient B) (a : Lattice B) :
    S.parameter t (x+embed a) = S.parameter t x + embed (S.shifted a) := by
  rw [parameter,parameter,shifted,S.maskAdd,S.maskEmbed,map_add,onLattice,add_assoc]

theorem multiplyShift (a : Lattice B) (k : ℕ) :
    S.shifted (k • a) = k • S.shifted a := by
  rw [shifted,shifted,←map_nsmul]
  congr 1
  funext j
  by_cases h : S.free j <;> simp [mask,h]

end Shape
end
end KSOuter