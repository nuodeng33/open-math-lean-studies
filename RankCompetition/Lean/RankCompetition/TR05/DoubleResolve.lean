module

public import RankCompetition.TR05.DoublePool
public import RankCompetition.TR05.SmallCheck

/-!
Finite tests on ordered dimension lists with mixed residual witnesses.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.TR05.Radix.Doubles

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Group.Growth RankCompetition.TR05.Confluence
variable {d h k : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} {p : Full n}

open RankCompetition.TR05.Confluence.Band.Search

def covered (hi : ℕ) (rows : Table d) : Bool :=
  allSorted d 2 (hi + 1) fun v =>
    let L := (List.finRange d).map v
    let r := L.prod/(1+len L)
    decide (r ≤ 9) || allows rows v r || visit pool d L ((r+1)/2)

def Reached (n : Fin d → ℕ) (r : ℕ) : Prop :=
  r ≤ 9 ∨ (∃ i, r ≤ n i) ∨ WorksAt n univ ((r+1)/2) ∨
    ∃ (m : Fin d → ℕ) (l : ℕ) (σ : Fin d ↪ Fin d),
      Ranked m l ∧ (∀ i, m i ≤ n (σ i)) ∧ r ≤ l+2

theorem resolve {hi r : ℕ} {rows : Table d}
    (ht : ∀ a ∈ rows, Ranked a.1 a.2) (hc : covered hi rows = true)
    (hn : ∀ i, 2 ≤ n i) (hm : ∀ i, n i ≤ hi)
    (hb : r * (1 + ∑ i, (n i - 1)) ≤ ∏ i, n i) : Reached n r := by
  let σ := Tuple.sort n
  let v := n ∘ σ
  let L := (List.finRange d).map v
  let R := L.prod / (1 + len L)
  have hv : FitsList n univ L := full n σ
  have hr : r ≤ R := by
    unfold R
    rw [← hv.volume,← hv.total]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hb
  have he : (decide (R ≤ 9) || allows rows v R || visit pool d L ((R+1)/2)) = true :=
    sorted_sound (p:=fun v => let l := (List.finRange d).map v
                              let t := l.prod/(1+len l)
                              decide (t ≤ 9) || allows rows v t || visit pool d l ((t+1)/2))
      hc (v:=v) (Tuple.monotone_sort n) (fun _ => hn _) (fun i => Nat.lt_succ_of_le (hm (σ i)))
  rw [Bool.or_eq_true,Bool.or_eq_true,decide_eq_true_eq] at he
  rcases he with (he|he)|he
  · exact .inl (hr.trans he)
  · simp only [allows,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,
      List.all_eq_true,decide_eq_true_eq,List.mem_finRange,true_and,forall_const] at he
    rcases he with ⟨i,hi'⟩|⟨a,ha,hk,hv⟩
    · exact .inr (.inl ⟨σ i,hr.trans hi'⟩)
    exact .inr (.inr (.inr ⟨a.1,a.2,σ.toEmbedding,ht a ha,hv,hr.trans hk⟩))
  exact .inr (.inr (.inl (fun p => (visit_sound works hn hv he p).down (by omega))))

end RankCompetition.TR05.Radix.Doubles
