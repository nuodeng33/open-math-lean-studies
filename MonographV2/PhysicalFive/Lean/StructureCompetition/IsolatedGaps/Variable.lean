module

public import StructureCompetition.IsolatedGaps.AffineField

/-! Bounded coefficient families and semialgebraic membership of varying register spaces. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection
open scoped Polynomial
noncomputable section

variable {E F G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  [AddCommGroup G] [Module ℝ G]

def Short (p : E → ℝ[X]) := ∃ n : ℕ, ∀ x, (p x).natDegree ≤ n

structure VariableReg (V : E → Reg) : Prop where
  test : ∀ {T : Type} [AddCommGroup T] [Module ℝ T] {f : T → E} {p : T → ℝ[X]},
    PMap f → Rows p → Short p → Semi (fun x => p x ∈ V (f x))

variable {V : E → Reg} {p q : E → ℝ[X]} {f : F → E}

lemma Rows.pull (hp : Rows p) (hf : PMap f) : Rows (fun x => p (f x)) :=
  fun i => (hp i).comp hf

omit [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] in
lemma Short.pull (hp : Short p) (f : F → E) : Short (fun x => p (f x)) := by
  obtain ⟨n,hn⟩ := hp
  exact ⟨n,fun _ => hn _⟩

omit [AddCommGroup E] [Module ℝ E] in
lemma Short.fixed (p : ℝ[X]) : Short (fun _ : E => p) := ⟨p.natDegree,fun _ => le_rfl⟩

omit [AddCommGroup E] [Module ℝ E] in
lemma Short.sub (hp : Short p) (hq : Short q) : Short (fun x => p x-q x) := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨m,hm⟩ := hq
  exact ⟨max n m,fun x => (natDegree_sub_le ..).trans (max_le_max (hn x) (hm x))⟩

omit [AddCommGroup E] [Module ℝ E] in
lemma Short.mul (hp : Short p) (hq : Short q) : Short (fun x => p x*q x) := by
  obtain ⟨n,hn⟩ := hp
  obtain ⟨m,hm⟩ := hq
  exact ⟨n+m,fun x => natDegree_mul_le.trans (Nat.add_le_add (hn x) (hm x))⟩

omit [AddCommGroup E] [Module ℝ E] in
lemma Short.scale (hp : Short p) (a : E → ℝ) : Short (fun x => C (a x)*p x) := by
  obtain ⟨n,hn⟩ := hp
  exact ⟨n,fun _ => (natDegree_C_mul_le ..).trans (hn _)⟩

lemma Rows.zero_test (hp : Rows p) (hd : Short p) : Semi (fun x => p x = 0) := by
  obtain ⟨n,hn⟩ := hd
  refine (Semi.all_finset (Finset.range (n+1)) (p := fun i x => (p x).coeff i = 0)
    (fun i _ => (hp i).zero)).congr ?_
  intro x
  constructor
  · intro h
    ext i
    rw [coeff_zero]
    rcases le_or_gt i n with hi|hi
    · exact h i (Finset.mem_range.mpr (by omega))
    exact coeff_eq_zero_of_natDegree_lt ((hn x).trans_lt hi)
  rintro he i _
  simp [he]

lemma variable_zero : VariableReg (fun _ : E => ⊥) := by
  constructor
  intro T _ _ f p _ hp hd
  exact (hp.zero_test hd).congr fun x => by simp only [Submodule.mem_bot]

lemma VariableReg.pull (h : VariableReg V) (hf : PMap f) :
    VariableReg (fun x => V (f x)) := by
  constructor
  intro T _ _ g p hg hp hd
  exact h.test (hf.comp hg) hp hd

lemma augmented_iff {W : Reg} {x y : ℝ[X]} :
    x ∈ augment W y ↔ ∃ a : ℝ, x-C a*y ∈ W := by
  constructor
  · intro h
    obtain ⟨u,hu,a,rfl⟩ := mem_augment.mp h
    exact ⟨a,by rw [smul_eq_C_mul,add_sub_cancel_right]; exact hu⟩
  rintro ⟨a,ha⟩
  exact mem_augment.mpr ⟨_,ha,a,by rw [smul_eq_C_mul,sub_add_cancel]⟩

theorem VariableReg.extend (h : VariableReg V) (hp : Rows p) (hd : Short p) :
    VariableReg (fun x => augment (V x) (p x)) := by
  constructor
  intro T _ _ f q hf hq he
  have hu : PMap (fun x : T × ℝ => f x.1) := hf.comp PMap.fst
  have hw := (hq.pull (PMap.fst (F := ℝ))).sub ((hp.pull hu).scale PMap.snd.scalar)
  have hb := (he.pull Prod.fst).sub ((hd.pull (fun x : T × ℝ => f x.1)).scale Prod.snd)
  exact (h.test hu hw hb).exists_vector.congr fun x =>
    (augmented_iff (x := q x) (y := p (f x)) (W := V (f x))).symm

end

end StructureCompetition.IsolatedGaps
