module

public import TensorFrontiers.TR10.Parameters

/-! All tolerances are tested before independently choosing the approximants. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open TensorFrontiers.Exact Set
open scoped Classical

namespace TensorFrontiers.TR10


namespace Projection

variable (d n r : ℕ)

def cpTest : Test (Slot d n r) :=
  Test.someBlock (labels (item d n r))
    (PairExpr.near (input d n r) (general d n r) (MvPolynomial.X (eps d n r)))

def symTest : Test (Slot d n r) :=
  Test.someBlock (labels (item d n r))
    (PairExpr.near (input d n r) (power d n r)
      (MvPolynomial.X (level d n r) + MvPolynomial.X (eps d n r)))

def inBorder : Test (Slot d n r) :=
  Test.all (eps d n r) ((Test.pos (MvPolynomial.X (eps d n r))).implies (cpTest d n r))

def nearBorder : Test (Slot d n r) :=
  Test.all (eps d n r) ((Test.pos (MvPolynomial.X (eps d n r))).implies (symTest d n r))

theorem inBorder_sound : (inBorder d n r).Sound :=
  ((Test.pos_sound _).implies ((Test.each_sound fun _ => Test.pos_sound _).someBlock _)).all _

theorem nearBorder_sound : (nearBorder d n r).Sound :=
  ((Test.pos_sound _).implies ((Test.each_sound fun _ => Test.pos_sound _).someBlock _)).all _

variable {d n r}

private theorem near_sound {A B : Word d n → PairExpr (Slot d n r)} {p} :
    (PairExpr.near A B p).Sound := Test.each_sound fun _ => Test.pos_sound _

theorem cpTest_iff (u : Slot d n r → ℝ) (hs : 0 < u (eps d n r)) :
    (cpTest d n r).accepts u ↔
    ∃ A : Factors d n r, dist (tRead u) (cp A) < u (eps d n r) := by
  rw [cpTest, Test.someBlock_iff near_sound]
  have aux (v) (hv : Test.Fixed (labels (item d n r)) u v) :
      (PairExpr.near (input d n r) (general d n r) (MvPolynomial.X (eps d n r))).accepts v ↔
      dist (tRead u) (cp (cRead v)) < u (eps d n r) := by
    have hε : atPoint v (MvPolynomial.X (eps d n r)) = u (eps d n r) :=
      (atPoint_X _ _).trans (hv _ (by simp [eps,item]))
    rw [PairExpr.near_iff _ _ _ _ (hs.trans_eq hε.symm), general_eval, hε, ← fixed_t hv]
    rfl
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨_,(aux _ hv).mp h⟩
  rintro ⟨A,hA⟩
  refine ⟨_, replace_fixed u A 0, (aux _ (replace_fixed u A 0)).mpr ?_⟩
  rwa [replace_c]

theorem symTest_iff (u : Slot d n r → ℝ) (hs : 0 < u (eps d n r))
    (ht : 0 ≤ u (level d n r)) :
    (symTest d n r).accepts u ↔
    ∃ B : Powers n r, dist (tRead u) (powers d B) < u (level d n r) + u (eps d n r) := by
  rw [symTest, Test.someBlock_iff near_sound]
  have aux (v) (hv : Test.Fixed (labels (item d n r)) u v) :
      (PairExpr.near (input d n r) (power d n r)
          (MvPolynomial.X (level d n r) + MvPolynomial.X (eps d n r))).accepts v ↔
      dist (tRead u) (powers d (pRead v)) < u (level d n r) + u (eps d n r) := by
    have hε : atPoint v (MvPolynomial.X (level d n r) + MvPolynomial.X (eps d n r)) =
        u (level d n r) + u (eps d n r) := by
      rw [map_add,atPoint_X,atPoint_X,hv _ (by simp [level,item]),hv _ (by simp [eps,item])]
    rw [PairExpr.near_iff _ _ _ _ ((add_pos_of_nonneg_of_pos ht hs).trans_eq hε.symm),
      power_eval, hε, ← fixed_t hv]
    rfl
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨_,(aux _ hv).mp h⟩
  rintro ⟨B,hB⟩
  refine ⟨_, replace_fixed u 0 B, (aux _ (replace_fixed u 0 B)).mpr ?_⟩
  rwa [replace_p]

theorem update_eps [DecidableEq (Slot d n r)] (u : Slot d n r → ℝ) (s : ℝ) :
    tRead (Function.update u (eps d n r) s) = tRead u := by
  funext a
  simp [tRead, input, PairExpr.read, Function.update_of_ne, target, eps]

theorem inBorder_iff (u : Slot d n r → ℝ) :
    (inBorder d n r).accepts u ↔ Border (tRead u) r := by
  let inst : DecidableEq (Slot d n r) := fun a b => Classical.propDecidable (a = b)
  have hc : (cpTest d n r).Sound :=
    (Test.each_sound fun _ => Test.pos_sound _).someBlock _
  rw [inBorder,Test.all_iff ((Test.pos_sound _).implies hc),Border, Metric.mem_closure_iff]
  simp only [Test.implies, Test.pos, atPoint_X, Function.update_self, Set.mem_range]
  apply forall_congr'
  intro s
  apply forall_congr'
  intro hs
  rw [cpTest_iff _ (by simpa using hs),update_eps,Function.update_self]
  constructor
  · rintro ⟨A,hA⟩
    exact ⟨_,⟨A,rfl⟩,hA⟩
  rintro ⟨_,⟨A,rfl⟩,hA⟩
  exact ⟨_,hA⟩

theorem nearBorder_iff (u : Slot d n r → ℝ) (ht : 0 ≤ u (level d n r)) :
    (nearBorder d n r).accepts u ↔
    Metric.infDist (tRead u) (Set.range (powers d (n := n) (r := r))) ≤ u (level d n r) := by
  let inst : DecidableEq (Slot d n r) := fun a b => Classical.propDecidable (a = b)
  have hc : (symTest d n r).Sound :=
    (Test.each_sound fun _ => Test.pos_sound _).someBlock _
  rw [nearBorder,Test.all_iff ((Test.pos_sound _).implies hc)]
  simp only [Test.implies, Test.pos, atPoint_X, Function.update_self]
  have hL (s : ℝ) : Function.update u (eps d n r) s (level d n r) = u (level d n r) :=
    Function.update_of_ne (by simp [level,eps]) _ _
  constructor
  · intro h
    apply le_of_forall_pos_lt_add
    intro s hs
    have hh := h s hs
    rw [symTest_iff _ (by simpa using hs) (by rwa [hL]),update_eps,
      Function.update_self,hL s] at hh
    obtain ⟨B,hB⟩ := hh
    exact (Metric.infDist_lt_iff (Set.range_nonempty _)).mpr ⟨_,⟨B,rfl⟩,hB⟩
  intro h s hs
  rw [symTest_iff _ (by simpa using hs) (by rwa [hL]),update_eps,
    Function.update_self,hL s]
  obtain ⟨_,⟨B,rfl⟩,hB⟩ := (Metric.infDist_lt_iff (Set.range_nonempty _)).mp
    (h.trans_lt (lt_add_of_pos_right _ hs))
  exact ⟨_,hB⟩

end Projection

end TensorFrontiers.TR10
