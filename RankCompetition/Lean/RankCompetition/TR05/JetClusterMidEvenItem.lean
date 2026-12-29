module

public import RankCompetition.TR05.JetClusterMidEvenBatches

/-! All internal shifts have room and avoid their source and primary receiver. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.MidEven
open Batches
namespace Model

variable {A q s k : ℕ} (G : Model A q s k)

def idle (s : ℕ) (i : Fin A) := i.val < s ∨ 3*s ≤ i.val

theorem idle_size (i : Fin A) (hi : idle s i) :
    size q s i = q ∧ size q s (G.f.symm i) = q := by
  obtain ⟨j,rfl⟩ := G.f.surjective i
  rw [G.f.symm_apply_apply]
  have := G.spread
  simp only [idle,G.after] at hi
  simp only [size,G.after]
  split_ifs at hi ⊢ <;> omega

theorem pass (i : Fin A) (hi : 2*s ≤ i.val) : idle s (G.f i) := by
  simp only [idle,G.after]
  split <;> omega

theorem jump (i : Fin A) (hi : i.val < 2*s) : (G.f i).val = i.val+s := by
  have := G.spread
  rw [G.after,ite_eq_left (by omega : i.val+s < A)]

def admissible (z : Batch (Fin A)) :=
  0 < z.n ∧ z.n ≤ 5 ∧ (z.n=1 → 2*s ≤ z.src.val) ∧
    (1 < z.n → idle s z.dst ∧ z.dst.val ≠ z.src.val ∧ z.dst.val ≠ (G.f z.src).val)

theorem right {u v : Fin A} {n c : ℕ} (hi : u.val < 2*s) (hj : 3*s ≤ v.val)
    (hn : 2 ≤ n) (hm : n ≤ 5) : G.admissible ⟨u,v,n,c⟩ := by
  simp only [admissible,idle,G.jump u hi]
  omega

theorem left (i : Fin s) {n c : ℕ} (hn : 2 ≤ n) (hm : n ≤ 5) :
    G.admissible ⟨G.high i,G.low i,n,c⟩ := by
  have hh := G.jump (G.high i) (by dsimp only [high];omega)
  simp only [admissible,idle,hh]
  dsimp only [high,low]
  omega

theorem shape (e : Labels A s k) (he : 0 < (G.batches e).count) : G.admissible (G.batches e) := by
  have hm := G.p.low
  have hn := G.p.top
  have hl (i : Fin s) : (G.low i).val < 2*s := by dsimp only [low];omega
  have hh (i : Fin s) : (G.high i).val < 2*s := by dsimp only [high];omega
  rcases e with ⟨⟨i,j⟩,u⟩|⟨i,u⟩|⟨i,u⟩
  · have hi := (G.slot_bounds i j).1
    fin_cases u
    · exact G.right (hl i) hi hm (by omega)
    · exact G.right (hl i) hi (n:=G.p.m+1) (by omega) (by omega)
    · exact G.right (hh i) hi (n:=3) (by decide) (by decide)
  · have hr (h : 0 < G.p.z+G.p.e) : 3*s ≤ (G.shared i).val := by
      simp only [shared,ite_eq_left h]
      omega
    fin_cases u
    · change 0 < G.p.z at he
      exact G.right (hl i) (hr (by omega)) (n:=3) (by decide) (by decide)
    · change 0 < G.p.e at he
      exact G.right (hh i) (hr (by omega)) (n:=3) (by decide) (by decide)
    · exact G.left i (n:=2) (by decide) (by decide)
    · exact G.left i (n:=3) (by decide) (by decide)
  fin_cases u
  · change G.admissible ⟨G.rest i,G.extra i,1,q-2*G.push i⟩
    simp [admissible,rest]
  change 0 < G.push i at he
  change G.admissible ⟨G.rest i,G.extra i,2,G.push i⟩
  unfold push at he
  split at he
  · have hs := G.safe he
    have hu := G.p.distinct he
    have := G.spread
    have hp := G.h.pos
    simp only [admissible,idle,G.after,rest,extra,step]
    split_ifs <;> omega
  omega

end Model

end RankCompetition.TR05.Jet.Cluster.MidEven
