module

public import RankCompetition.TR05.JetMark

/-!
Distribute the distinguished rows with an exact capacity constraint and no uniform rounding of their loads.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open RankCompetition.TR05.Group
variable {n s f : ℕ} (hs : 0 < s) (hn : s ≤ n)

theorem fixed_participants (c d : Fin f → Fin n) (a : Fin n) :
    participants (assignRows hs hn c) a = participants (assignRows hs hn d) a := by
  ext i
  cases i with
  | none => rw [participants,participants,mem_filter,mem_filter]; rfl
  | some i =>
    have h (v : Fin f → Fin n) : some i ∈ participants (assignRows hs hn v) a := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      exact (Equiv.swap (⟨0,hs.trans_le hn⟩ : Fin n) (v i)).surjective a
    exact iff_of_true (h c) (h d)

theorem home_count (c : Fin f → Fin n) (a : Fin n) :
    (fiber (assignRows hs hn c).home a).card =
      (if a.val = 0 then 1 else 0) + (fiber c a).card := by
  have he {I : Type} [Fintype I] (u : I → Fin n) :
      (fiber u a).card = ∑ i, if u i = a then 1 else 0 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one];rfl
  rw [he,he,Fintype.sum_option]
  change (if (⟨0,hs.trans_le hn⟩ : Fin n) = a then 1 else 0) + _ = _
  congr 1
  simp only [Fin.ext_iff,eq_comm]

theorem places (h M : ℕ) (hh : 0 < h)
    (hsz : (s+f*n)*(n+h) ≤ n*M)
    (hmax : s+f*n + (f+1)*(h-1) + 1 ≤ M) :
    ∃ c : Fin f → Fin n, ∀ a, rowCost (assignRows hs hn c) h a ≤ M := by
  let z : Fin n := ⟨0,hs.trans_le hn⟩
  let D := assignRows hs hn (fun _ : Fin f => z)
  let r := s + f*n
  let t (a : Fin n) := r + (participants D a).card * (h-1) + if a.val = 0 then 1 else 0
  have hcap (a) : t a ≤ M := by
    have h1 := card_le_univ (participants D a)
    rw [Fintype.card_option,Fintype.card_fin] at h1
    have h2 := Nat.mul_le_mul_right (h-1) h1
    unfold t r
    split <;> omega
  have hsum : ∑ a, t a = n*r + r*(h-1) + 1 := by
    have hi : ∑ a : Fin n, (if a.val = 0 then 1 else 0) = 1 := by
      rw [sum_eq_single z]
      · simp [z]
      · intro a _ ha
        exact ite_eq_right (fun h => ha (Fin.ext h))
      simp
    unfold t
    rw [sum_add_distrib,sum_add_distrib,hi,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
      ← sum_mul,participant_sum,widths_sum]
  have hroom : Fintype.card (Fin f) ≤ ∑ a, (M - t a) := by
    have ha : (∑ a, t a) + ∑ a, (M - t a) = n*M := by
      rw [← sum_add_distrib,sum_congr rfl (fun a _ => Nat.add_sub_of_le (hcap a)),
        sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    have hr : f + 1 ≤ r := by
      have hf := Nat.mul_le_mul_left f (show 1 ≤ n by omega)
      rw [mul_one] at hf
      unfold r;omega
    have hb : n*r + r*(h-1) + r ≤ n*M := by
      rw [add_assoc,← Nat.mul_succ, show (h-1).succ = h by omega,mul_comm n r,← mul_add]
      exact hsz
    rw [Fintype.card_fin]
    omega
  obtain ⟨c,hc⟩ := assign (fun a => M - t a) hroom
  refine ⟨c,fun a => ?_⟩
  rw [rowCost,home_count,widths_sum,fixed_participants hs hn c (fun _ => z),← add_assoc]
  change t a + (fiber c a).card ≤ M
  exact (Nat.add_le_add_left (hc a) _).trans_eq (Nat.add_sub_of_le (hcap a))

end RankCompetition.TR05.Jet
