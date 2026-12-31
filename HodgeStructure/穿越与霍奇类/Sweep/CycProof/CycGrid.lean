import CycDual

/-! One common descent, with all slots solved at once. -/
namespace CycGrid
open CycGauge CycLevels CycPair CycQuot
variable {N : ℕ} [NeZero N] {R I : Type*} [AddCommGroup R]

structure Board (N : ℕ) [NeZero N] (R I : Type*) [AddCommGroup R] where
  cell : I → Surface N R
  act : ZMod N → R →+ R
  common : ∀ i, (cell i).act = act
  unit : ∀ r, act 0 r = r
  compose : ∀ i j r, act (i+j) r = act i (act j r)
  joint : ∀ a : I → Row N, (∀ i, mass (a i) = 0) → ∃ r, ∀ i, (cell i).read r = a i

def codes (N : ℕ) [NeZero N] (I : Type*) : (I → rows N) →+ (I → ZMod N) :=
  AddMonoidHom.mk' (fun x i => readCode N (x i)) (fun x y => funext fun i =>
    map_add (readCode N) (x i) (y i))

theorem onto (N : ℕ) [NeZero N] (I : Type*) : Function.Surjective (codes N I) := by
  intro y
  choose x hx using fun i => CycQuot.onto N (y i)
  exact ⟨x,funext hx⟩

namespace Board
variable (B : Board N R I)

def admits (a : I → rows N) : Prop :=
  ∃ x : ZMod N → R, (∑ j, x j)=0 ∧ (∀ i j, x (i+j) = B.act i (x j)) ∧
     ∀ i, (B.cell i).read (x 0) = (a i).val

theorem allZero {a : I → rows N} (h : B.admits a) : codes N I a = 0 := by
  obtain ⟨x,hx,he,ha⟩ := h
  funext i
  have hh : (B.cell i).admissible x := by
    unfold Surface.admissible
    rw [B.common]
    exact ⟨hx,he⟩
  have hz := (B.cell i).forced hh
  rw [ha i] at hz
  exact (test (show mass (a i).val = 0 from (a i).property)).mpr hz

theorem allAtOnce {a : I → rows N} (h : codes N I a = 0) : B.admits a := by
  have hl (i : I) : level 1 (a i).val :=
    (test (show mass (a i).val = 0 from (a i).property)).mp (congrFun h i)
  choose b hb he using hl
  obtain ⟨r,hr⟩ := B.joint b hb
  let v := B.act 1 r - r
  refine ⟨fun i => B.act i v,?_, fun i j => B.compose i j v,?_⟩
  · simp only [v,map_sub,← B.compose,Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  · intro i
    change (B.cell i).read (B.act 0 v) = (a i).val
    rw [B.unit,← he i]
    funext k
    change (B.cell i).read (B.act 1 r-r) k = diff (b i) k
    rw [map_sub,Pi.sub_apply,← B.common i,(B.cell i).equi,hr]
    rfl

def actual : AddSubgroup (I → rows N) where
  carrier := {a | B.admits a}
  zero_mem' := B.allAtOnce (map_zero _)
  add_mem' := fun {a b} ha hb =>
    B.allAtOnce (by rw [map_add,B.allZero ha,B.allZero hb,add_zero])
  neg_mem' := fun {a} ha =>
    B.allAtOnce (by rw [map_neg,B.allZero ha,neg_zero])

theorem actualKer : B.actual = (codes N I).ker := by
  ext a
  rw [AddMonoidHom.mem_ker]
  exact ⟨B.allZero,B.allAtOnce⟩

noncomputable def quotient : ((I → rows N) ⧸ B.actual) ≃+ (I → ZMod N) := by
  rw [B.actualKer]
  exact QuotientAddGroup.quotientKerEquivOfSurjective _ (CycGrid.onto N I)

theorem exactSize : Nonempty (((I → rows N) ⧸ B.actual) ≃+ (I → ZMod N)) := ⟨B.quotient⟩

end Board
end CycGrid
