import Ray481
import Layer481

/-! The radial formulas agree on lower faces. Their finite sum of
displacements is continuous on the entire punctured layer. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set Filter Topology
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {V : Type} [Fintype V]

namespace Centers481
variable {r : Mark481 V} {k : ℕ} {T : Set Plane} (C : Centers481 r k T)

def move (t : unitInterval) (x : Plane) : V → ℝ :=
  bary481 r x + ∑ c ∈ C.finite.toFinset, (ray481 r c x t - bary481 r x)

theorem move_fixed (t : unitInterval) (x : Plane) (hx : x ∈ (level481 r k)) :
    C.move t x = bary481 r x := by
  have sub : ∀ c ∈ T, ¬ footprint481 r c ⊆ footprint481 r x := by
    intro c hc h
    rcases hx with d|m
    · exact (C.1 _ hc).1 (small_drops481 r d h)
    exact (Nat.not_succ_le_self k) ((C.1 _ hc).2.ge.trans ((Finset.card_le_card h).trans m))
  unfold move
  rw [Finset.sum_eq_zero,add_zero]
  intro c hc
  have h := weight_off481 r c x (sub c (C.finite.mem_toFinset.mp hc))
  apply sub_eq_zero.mpr
  funext i
  simp [ray481,h]

theorem move_on (t : unitInterval) (x : Plane) {c : Plane} (hc : c ∈ T)
    (eq : footprint481 r c = footprint481 r x) : C.move t x = ray481 r c x t := by
  unfold move
  rw [Finset.sum_eq_single_of_mem c (C.finite.mem_toFinset.mpr hc)]
  · abel
  intro d hd hdc
  have mem := C.finite.mem_toFinset.mp hd
  have n : ¬footprint481 r d ⊆ footprint481 r x := by
    rw [← eq]
    intro e
    exact hdc (C.2.1 mem hc (Finset.eq_of_subset_of_card_le e
      ((C.1 _ hc).2.le.trans (C.1 _ mem).2.ge)))
  apply sub_eq_zero.mpr
  funext i
  simp [ray481,weight_off481 r d x n]

include C in
theorem move_cases (x : Plane) (hx : x ∈ (level481 r (k+1))) :
    x ∈ (level481 r k) ∨ ∃ c ∈ T, footprint481 r c = footprint481 r x := by
  by_cases h : x ∈ (level481 r k)
  · exact Or.inl h
  have d : x ∉ drop481 := fun e => h (Or.inl e)
  have a : ¬(footprint481 r x).card ≤ k := fun e => h (Or.inr e)
  have b := hx.resolve_left d
  exact Or.inr (C.2.2 x d (by omega))

theorem move_body (t : unitInterval) (x : Plane) (hx : x ∈ (level481 r (k+1) \ T)) :
    C.move t x ∈ body481 r false := by
  rcases C.move_cases x hx.1 with h|⟨c,hc,e⟩
  · rw [C.move_fixed t x h]
    exact bary_body481 r x
  have n : x ≠ c := fun u => hx.2 (u.symm ▸ hc)
  rw [C.move_on t x hc e]
  exact face_body481 r (bary_body481 r x) (ray_valid481 r c x t n) (ray_face481 r c x t n)

theorem move_continuous : Continuous fun z : unitInterval × ↥(level481 r (k+1) \ T) => C.move z.1 z.2.val := by
  have g : Continuous fun z : unitInterval × ↥(level481 r (k+1) \ T) => bary481 r z.2.val :=
    (continuous_bary481 r).comp (continuous_subtypeVal.comp continuous_snd)
  apply g.add
  apply continuous_finsetSum
  intro c hc
  have mem := C.finite.mem_toFinset.mp hc
  have n (z : unitInterval × ↥(level481 r (k+1) \ T)) : z.2.val ≠ c :=
    fun e => z.2.property.2 (e.symm ▸ mem)
  have w : Continuous fun z : unitInterval × ↥(level481 r (k+1) \ T) => weight481 r c z.2.val :=
    (continuous_weight481 r c).comp (continuous_subtypeVal.comp continuous_snd)
  have t : Continuous fun z : unitInterval × ↥(level481 r (k+1) \ T) => (z.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  apply Continuous.sub _ g
  apply continuous_pi
  intro i
  exact (((continuous_apply i).comp g).sub
    ((t.mul w).mul (continuous_const (y:=bary481 r c i)))).div
      ((continuous_const (y:=(1:ℝ))).sub (t.mul w))
      (fun z => (ray_scale481 r c z.2.val z.1 (n z)).ne')

def moved (t : unitInterval) (x : ↥(level481 r (k+1) \ T)) : Plane :=
  planeOf481 r ⟨_,C.move_body t x.val x.property⟩

theorem moved_bary (t : unitInterval) (x : ↥(level481 r (k+1) \ T)) :
    bary481 r (C.moved t x) = C.move t x.val :=
  bary_planeOf481 r _

theorem moved_fixed (t : unitInterval) (x : ↥(level481 r (k+1) \ T)) (h : x.val ∈ (level481 r k)) :
    C.moved t x = x.val :=
  bary_injective481 r ((C.moved_bary t x).trans (C.move_fixed _ _ h))

theorem moved_zero (x : ↥(level481 r (k+1) \ T)) : C.moved 0 x = x.val := by
  apply bary_injective481 r
  rw [C.moved_bary]
  rcases C.move_cases _ x.property.1 with h|⟨c,hc,e⟩
  · exact C.move_fixed _ _ h
  rw [C.move_on _ _ hc e]
  funext i
  simp [ray481]

theorem moved_stay (t : unitInterval) (x : ↥(level481 r (k+1) \ T)) : C.moved t x ∈ (level481 r (k+1) \ T) := by
  rcases C.move_cases _ x.property.1 with h|⟨c,hc,e⟩
  · rw [C.moved_fixed _ _ h]
    exact x.property
  have n : x.val ≠ c := fun a => x.property.2 (a.symm ▸ hc)
  have law : bary481 r (C.moved t x) = ray481 r c x.val t :=
    (C.moved_bary _ _).trans (C.move_on _ _ hc e)
  have sub : footprint481 r (C.moved t x) ⊆ footprint481 r c := by
    rw [e,footprint481,law]
    exact ray_face481 r c x.val t n
  refine ⟨Or.inr ((Finset.card_le_card sub).trans (C.1 _ hc).2.le),?_⟩
  intro m
  have eq := C.2.1 m hc (Finset.eq_of_subset_of_card_le sub
    ((C.1 _ hc).2.le.trans (C.1 _ m).2.ge))
  exact ray_away481 r c x.val t n (law.symm.trans (congrArg (bary481 r) eq))

theorem moved_finish (x : ↥(level481 r (k+1) \ T)) : C.moved 1 x ∈ (level481 r k) := by
  rcases C.move_cases _ x.property.1 with h|⟨c,hc,e⟩
  · rwa [C.moved_fixed _ _ h]
  have n : x.val ≠ c := fun a => x.property.2 (a.symm ▸ hc)
  have law : bary481 r (C.moved 1 x) = ray481 r c x.val 1 :=
    (C.moved_bary _ _).trans (C.move_on _ _ hc e)
  have sub : footprint481 r (C.moved 1 x) ⊆ footprint481 r c := by
    rw [e,footprint481,law]
    exact ray_face481 r c x.val 1 n
  have miss : ¬footprint481 r c ⊆ footprint481 r (C.moved 1 x) := by
    change ¬footprint481 r c ⊆ face481 (bary481 r (C.moved 1 x))
    rw [law]
    exact ray_miss481 r c x.val
  have h := Finset.card_lt_card (show footprint481 r (C.moved 1 x) ⊂ footprint481 r c from ⟨sub,miss⟩)
  rw [(C.1 _ hc).2] at h
  exact Or.inr (Nat.le_of_lt_succ h)

def collapse : Collapse481 (level481 r (k+1) \ T) (level481 r k) where
  H := ⟨fun z => C.moved z.1 z.2, (continuous_planeOf481 r).comp
    (C.move_continuous.subtype_mk (fun z => C.move_body z.1 z.2.val z.2.property))⟩
  stay := C.moved_stay
  start := C.moved_zero
  finish := C.moved_finish
  fixed := C.moved_fixed

#print axioms move_on
#print axioms move_continuous
#print axioms moved_stay
#print axioms moved_finish
#print axioms collapse
end Centers481
end
end MultiplicationBudget.DropUnion.Twisted481
