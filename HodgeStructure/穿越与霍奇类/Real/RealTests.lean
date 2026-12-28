import RealDecoder
import RealAtoms
import RealAtomPoly
open Finset OrderWindow
open scoped Classical
noncomputable section
namespace BoundaryGram

variable {s n : ℕ} {R : ℝ} {T : Finset ℕ}

/-- Same row weights and a shared zero anchor. The observations agree
exactly at the prescribed positive orders. -/
theorem prescribed_pair (hc : T.card + 1 = 2*s) :
    ∃ z y : Fin (2*s+1) → Fin (2*s+1) → ℝ, ∃ c : Fin (2*s+1) → ℝ,
      (∃ a, z a = 0 ∧ y a = 0) ∧ (entries z).card = s ∧ (entries y).card = s ∧
      ∀ j, moment z c 0 j = moment y c 0 j ↔ j+1 ∈ T := by
  obtain ⟨z,y,c,ha,hz,hy,hm⟩ :=
    diagonal_pair_exact s (atomPoly T).coeff (atom_coeff T)
  refine ⟨z,y,c,ha,hz,hy,fun j => ?_⟩
  rw [← sub_eq_zero,hm,atom_test T hc]

theorem hide {k : ℕ} (ht : T.card < 2*s) (hk : k ∉ T) :
    ∃ U : Finset ℕ, T ⊆ U ∧ U.card+1 = 2*s ∧ k ∉ U := by
  let V := (range (2*s)).erase k
  have ge : 2*s-1 ≤ V.card := by
    unfold V
    rw [card_erase_eq_ite,card_range]
    split <;> omega
  obtain ⟨U,hu,hu',hc⟩ := exists_subsuperset_card_eq (subset_union_left (s₁ := T) (s₂ := V))
    (show T.card ≤ 2*s-1 by omega) (ge.trans (card_le_card subset_union_right))
  refine ⟨U,hu,by omega,fun hv => ?_⟩
  exact (mem_union.mp (hu' hv)).elim hk (notMem_erase _ _)

/-- Exact recovery of one scalar score from a fixed set of positive
orders. A single function must work on every finite real input with
a zero anchor and at most s distinct nonzero Gram entries. -/
def Decodes (s n : ℕ) (R : ℝ) (T : Finset ℕ) : Prop :=
  ∃ f : (T → ℝ) → ℝ, ∀ {X Z : Type} [Fintype X] [Fintype Z]
    (z : X → Z → ℝ) (c : X → ℝ), (∃ x, z x = 0) → (entries z).card ≤ s →
      f (probes z c T) = score z c R n

theorem decode_large (hp : ∀ k ∈ T, 0 < k) (ht : Alternates T) (hc : 2*s ≤ T.card) :
    Decodes s n R T := by
  refine ⟨fun v => blindDecode s T v R n,?_⟩
  intro X Z _ _ z c _ hs
  exact sum_congr rfl fun j _ => congrArg ((R^(j+1))^2 * ·) (blind_exact z c hs hc hp ht j)

theorem decode_direct (h : Icc 1 n ⊆ T) : Decodes s n R T := by
  have hi (i : Fin n) : i.val+1 ∈ T := h (mem_Icc.mpr ⟨by omega,by omega⟩)
  refine ⟨fun v => ∑ i : Fin n, (R^(i.val+1))^2 * v ⟨i.val+1,hi i⟩,?_⟩
  intro X Z _ _ z c _ _
  unfold score probes
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun _ _ => rfl

theorem initial_good (k : ℕ) : Alternates (Icc 1 k) := by
  intro a ha b hb hl he
  rw [mem_Icc] at ha hb
  have h : b ≤ a+1 := by
    by_contra! hh
    exact he (a+1) (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) hh
  omega

theorem default_plan : BlindPlan (fun s => Icc 1 (2*s)) := by
  intro t
  exact ⟨by rw [Nat.card_Icc];omega, fun _ hk => (mem_Icc.mp hk).1,initial_good _⟩

theorem decode_initial (h : min n (2*s) ≤ T.card) (ht : T = Icc 1 T.card) :
    Decodes s n R T := by
  rcases min_le_iff.mp h with hn|hs
  · apply decode_direct
    exact fun i hi => by
      rw [ht]
      exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hn⟩
  exact decode_large (fun _ hi => (mem_Icc.mp (ht ▸ hi)).1) (by rw [ht];exact initial_good _) hs

end BoundaryGram
end
