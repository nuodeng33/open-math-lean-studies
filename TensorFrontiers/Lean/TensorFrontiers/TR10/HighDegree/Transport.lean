module

public import TensorFrontiers.TR10.HighDegree.Resolvent

/-! Changing several frozen arguments transports tangent images by a common invertible matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

theorem rank_carried {A : Sq r} {P Q : Plane r}
    (ha : A.det ≠ 0) (h : ∀ v ∈ P, A *ᵥ v ∈ Q) :
    finrank ℂ P ≤ finrank ℂ Q := by
  have hle : P ≤ Q.map A⁻¹.mulVecLin := by
    intro v hv
    exact ⟨A *ᵥ v, h _ hv, cancel_left ha _⟩
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le _ _)

theorem carry_le {A : Sq r} {P : Plane r} {m : Family d n r}
    {x : Config d n} {I : Finset (Fin d)}
    (h : A *ᵥ m x ∈ P) (hp : ∀ i ∈ I, ∀ u, A *ᵥ m (Function.update x i u) ∈ P) :
    dirs m x I ≤ P.comap A.mulVecLin :=
  dirs_le h hp

namespace System
variable {T : Tensor d n} {F : Frame T r} (S : System F)
  {x : Config d n} {I K : Finset (Fin d)}

theorem moved_value {i : Fin d} (hi : Available F i)
    (w : Config d n) (b : Space n) (hb : (S.R i (w i)).det ≠ 0) :
    F.m (Function.update w i b) =
      (S.R i b * (S.R i (w i))⁻¹) *ᵥ F.m w := by
  rw [S.R_step hi, ← mulVec_mulVec, S.R_word hi w, cancel_left hb]

theorem carry (hx : Large F.m x I) (hK : Disjoint I K)
    (z : Config d n) (hz : ∀ i ∈ K, (S.R i (z i)).det ≠ 0) :
    ∃ (y : Config d n) (A : Sq r), Varies x y K ∧ (∀ i ∈ K, y i = z i) ∧
      A.det ≠ 0 ∧ (∀ i u, Commute A (S.R i u)) ∧ F.m y = A *ᵥ F.m x ∧
      ∀ i ∈ I, ∀ u, F.m (Function.update y i u) = A *ᵥ F.m (Function.update x i u) := by
  induction K using Finset.induction_on with
  | empty =>
    refine ⟨x, 1, Varies.refl _ _, by simp, by simp, ?_, by simp, ?_⟩
    · exact fun _ _ => Commute.one_left _
    simp
  | @insert k K hk ih =>
    have hki : k ∉ I := fun e => Finset.disjoint_left.mp hK e (mem_insert_self _ _)
    have ha := available_of_large hx hki
    obtain ⟨y, A, hv, he, hd, hcom, hb, hmove⟩ :=
      ih (Disjoint.mono_right (subset_insert _ _) hK) fun i hi => hz i (mem_insert_of_mem hi)
    have hy : (S.R k (y k)).det ≠ 0 := by
      rw [hv k hk]
      exact S.R_invertible (spanning_of_image hki (frame_full hx))
    let L := S.R k (z k) * (S.R k (y k))⁻¹
    refine ⟨Function.update y k (z k), L * A, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have hne : j ≠ k := fun e => hj (mem_insert.mpr (.inl e))
      rw [Function.update_of_ne hne, hv j (fun e => hj (mem_insert_of_mem e))]
    · intro j hj
      by_cases hne : j = k
      · simp [hne]
      rw [Function.update_of_ne hne, he j ((mem_insert.mp hj).resolve_left hne)]
    · rw [Matrix.det_mul, show L = _ from rfl, Matrix.det_mul]
      exact mul_ne_zero (mul_ne_zero (hz k (mem_insert_self _ _)) (inv_regular hy)) hd
    · intro i u
      exact Commute.mul_left ((S.R_comm k i (z k) u).mul_left
        (commute_inv hy (S.R_comm _ _ _ _))) (hcom i u)
    · rw [S.moved_value ha y (z k) hy, hb, mulVec_mulVec]
    · intro i hi u
      have hne : k ≠ i := fun e => hki (e.symm ▸ hi)
      have hu : (S.R k ((Function.update y i u) k)).det ≠ 0 := by
        rwa [Function.update_of_ne hne]
      rw [Function.update_comm hne, S.moved_value ha _ _ hu, Function.update_of_ne hne,
        hmove i hi u, mulVec_mulVec]

theorem carry_reach {y : Config d n} {A : Sq r} (hcom : ∀ i u, Commute A (S.R i u))
    (hb : F.m y = A *ᵥ F.m x) {i : Fin d} (hi : Available F i)
    (hy : (S.R i (y i)).det ≠ 0) :
    A *ᵥ (S.R i (y i))⁻¹ *ᵥ F.m x = F.m (Function.update y i S.c) := by
  rw [mulVec_mulVec, (commute_inv hy (hcom _ _).symm).eq.symm, ← mulVec_mulVec,
    ← hb, S.R_word hi y, cancel_left hy]

theorem reach_le (hx : Large F.m x I) {i : Fin d} (hi : i ∉ I) :
    S.reach i (F.m x) ≤ dirs F.m x I := by
  apply Submodule.span_le.mpr
  rintro _ ⟨z, hz, rfl⟩
  let w : Config d n := fun _ => z
  obtain ⟨y, A, _, he, hd, hcom, hb, hm⟩ := S.carry hx
    (show Disjoint I {i} from Finset.disjoint_singleton_right.mpr hi) w
    (fun j hj => by rw [mem_singleton.mp hj]; exact hz)
  have hy : (S.R i (y i)).det ≠ 0 := by
    rw [he i (mem_singleton_self _)]
    exact hz
  have hn : F.m y ≠ 0 := by
    rw [hb]
    exact fun h => hx.nz (Matrix.mulVec_injective_of_isUnit (regular A hd)
      (h.trans (mulVec_zero A).symm))
  have hle : dirs F.m x I ≤ (dirs F.m y I).comap A.mulVecLin := by
    apply carry_le
    · rw [← hb]
      exact dirs_base _ _ _
    intro j hj u
    rw [← hm j hj u]
    exact dirs_update hj _
  have hr := rank_carried (P := dirs F.m x I) (Q := dirs F.m y I) hd hle
  have hl : Large F.m y I := ⟨hn, fun u hu => (hx.bound u hu).trans hr⟩
  have heq : dirs F.m x I = (dirs F.m y I).comap A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_le hle
    exact (rank_carried hd (P := (dirs F.m y I).comap A.mulVecLin)
      (Q := dirs F.m y I) (fun _ hu => hu)).trans (Submodule.finrank_mono
        (dirs_mono (subset_univ _)) |>.trans (hx.bound y hn))
  have hrc := S.carry_reach hcom hb (available_of_large hx hi) hy
  rw [he i (mem_singleton_self _)] at hrc
  rw [heq]
  change A *ᵥ (S.R i z)⁻¹ *ᵥ F.m x ∈ dirs F.m y I
  rw [show A *ᵥ (S.R i z)⁻¹ *ᵥ F.m x = _ from hrc]
  exact hl.update_mem _ _

end System

end TensorFrontiers.TR10.HighDegree
