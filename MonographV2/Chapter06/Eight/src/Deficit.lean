import LeafTools
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.RealHistory
theorem always_card (l:GateWord) : (gatePivots l).card≤l.length+2 := by
  induction l with
  | nil => decide
  | cons t l ih =>
    obtain ⟨a,b,z⟩:=t
    have hh:=Finset.card_insert_le z (gatePivots l)
    rw [gatePivots,List.length_cons];omega
theorem low_always {l:GateWord} {a:ℕ} (ha:a∈gatePivots l) (hp:0<a) :
    (lowInputs (gatePivots l) a).card≤l.length := by
  have hs : lowInputs (gatePivots l) a ⊆ ((gatePivots l).erase 0).erase a := by
    intro i hi
    obtain ⟨hi,hl,hr⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨hr.ne,Finset.mem_erase.mpr ⟨hl.ne',hi⟩⟩
  have he := Finset.card_le_card hs
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp.ne',ha⟩),
      Finset.card_erase_of_mem (gate_zero l)] at he
  have hc:=always_card l;omega
theorem rate_cap {a b:ℕ} (z:ℕ) {l:GateWord} (ha:a∈gatePivots l)
    (hb:b∈gatePivots l) (hp:0<b) (ho:b≤a) :
    fee56 (gatePivots l) a b z ≤ 2*l.length := by
  apply (cost_basic ..).trans; apply (min_le_left ..).trans
  have a1:=low_always ha (hp.trans_le ho)
  have a2:=low_always hb hp;omega
theorem deficit (S:Finset GateWord) : ∀ {r l}, l.length+r=8 →
    cash l+l.length+9<l.length^2 → sieve S r l=true := by
  intro r;induction r with
  | zero =>
    intro l n h;have len:l.length=8:=by omega
    have hc:=always_card l
    have hf:=Finset.card_filter_le (gatePivots l) (fun i=>i≤56)
    rw [len] at h hc
    apply leaf_budget (n:=cash l) le_rfl
    omega
  | succ r ih =>
    intro l n h;rw [sieve,decide_eq_true_eq]
    intro a ha b hb hp ho z _ _ _ _
    have nxt:=rate_cap z ha hb hp ho
    apply ih
    · simp only [List.length_cons];omega
    · rw [cash,List.length_cons,add_sq];omega
theorem illegal_prefix (S:Finset GateWord) : ∀ (r:ℕ) {l}, gpK l=false → sieve S r l=true := by
  intro r;induction r with
  | zero => exact fun h=>leaf_bad h
  | succ r ih =>
    intro l h;rw [sieve,decide_eq_true_eq]
    intro a _ b _ _ _ z _ _ _ _;exact ih (bad_more (a,b,z) h)
#print axioms deficit
#print axioms illegal_prefix
end MF25.ChapterSix.Table56
