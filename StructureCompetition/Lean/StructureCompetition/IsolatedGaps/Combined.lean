module

public import StructureCompetition.IsolatedGaps.Original

/-! Joint consequences with the original fold constraint kept in every actual two-gate extension. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set RealProjection
open scoped Polynomial
noncomputable section

variable {l : Level} {c : ℝ} {Y : ℝ[X]} {z β g : ℝ}

theorem joint_input {x : VectorAt l.degree} (hx : x ∈ joint l c) {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    input l.degree a b x ∈ joint l c := by
  rcases hx with (h|⟨m,hm,h⟩)|h
  · exact .inl (.inl (literal_input h ha b))
  · exact .inl (.inr ⟨m,hm,saturate_input h ha b⟩)
  exact .inr (thick_input h ha b)

theorem joint_closed_semi (l : Level) (c : ℝ) :
    Semi (fun x => x ∈ (jointCone l c).carrier) :=
  (SemiGeometry.semi_closure (joint_semi l c)).preimage
    (PMap.linear (readCoeffs l.degree).toLinearEquiv.toLinearMap)

lemma included (l : Level) (c : ℝ) : baseSet l c ⊆ joint l c :=
  (compare _ _).1.trans literal_subset

theorem joint_moving (h : Head .eight Y z β g) (hm : Moves β Y) (c : ℝ) :
    coordinates (Level.eight.degree+1) Y ∈ joint .eight c := by
  rcases moving_mem h hm c with he|he
  · exact included _ _ he
  exact Or.inr he

theorem joint_fixed (h : Head .eight Y z 1 g) {t : ℝ} (ht : t ∈ fourSlopes)
    (he : FixedHit t Y) (c : ℝ) :
    coordinates (Level.eight.degree+1) Y ∈ joint .eight c := by
  exact Or.inr (extra_mem h (Or.inl ⟨t,ht,he⟩))

theorem joint_true {p : ℝ[X]} {m : Level} (h : l.budget ≤ m.budget)
    (P : Prefix) (W : Reg) (hw : Program (actual l P) (m.budget-l.budget) W)
    (hp : p ∈ W) (hd : p.natDegree = m.degree) {a : ℝ} (ha : a ≠ 0) (b c : ℝ) :
    coordinates (m.degree+1) (p.comp (affine a b)) ∈ joint m c := by
  exact Or.inl (.inr (genuine_mem h P W hw hp hd ha b))

theorem joint_exact {x : VectorAt l.degree} (hc : 1/2 ≤ |displacement l c|)
    (ht : (make x).coeff l.degree ≠ 0) : x ∈ joint l c := included _ _ (exact_all hc ht)

theorem joint_drop {x : VectorAt l.degree} (ht : (make x).coeff l.degree = 0) (c : ℝ) :
    x ∈ closure (joint l c) := closure_mono (included _ _) (drop_closure ht c)

end

end StructureCompetition.IsolatedGaps
