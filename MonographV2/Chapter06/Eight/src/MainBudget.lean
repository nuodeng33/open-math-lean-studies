import PackedShapes
namespace MF25.ChapterSix.MainBudget
open Polynomial StructureCompetition.PencilSelection
open MF25.ChapterSix.ForcedHigh MF25.ChapterSix.LowColumns MF25.ChapterSix.PackedBudget
open MF25.ChapterSix.PackedSupport MF25.ChapterSix.PackedShapes
open scoped Polynomial
noncomputable section
def bounds (D : Finset ℕ) (a b z : ℕ) (cuts : List ℕ) : ℕ :=
  cuts.foldr (fun u n => min (packFee D a b z u) (min (globalFee D a b z u) n))
    (best D a b z z)
def charge (D : Finset ℕ) (a b z : ℕ) :=
  bounds D a b z (rowDegrees D a b ++ degrees D a b)
def total : GateWord → ℕ
  | [] => 0
  | (a,b,z)::l => total l+charge (gatePivots l) a b z
def legal : GateWord → Prop
  | [] => True
  | (a,b,z)::l => legal l ∧ possible (degrees (gatePivots l) a b) z

theorem exact_budget {l : GateWord} {V : Reg} (hist : GateHistory l V) :
    Funded V (gatePivots l) (total l) ∧ legal l := by
  induction hist with
  | start => exact ⟨funded_start,trivial⟩
  | @push l V p q a b z prev hp hq ha hb hn hm pay ih =>
    obtain ⟨⟨e,s,hg,hr,hk⟩,ihleg⟩ := ih
    obtain ⟨e',_,hg',_,_⟩ := pay
    have hrmem : rowRemainder (gatePivots l) e (p*q) ∈ augment V (p*q) :=
      (augment V (p*q)).sub_mem (new_mem V (p*q)) (old_mem (hg.proj_mem _))
    obtain ⟨hnz,hnd⟩ := hg.enter hn
    have hz := (Finset.mem_insert.mp (hg'.shape _ hrmem hnz)).resolve_right hnd
    obtain ⟨hw,hd,he,_,hs⟩ := hg.new_column hn
    rw [hz] at hs hd
    refine ⟨?_,ihleg,history_pivot prev hg hp hq ha hb hm.2.2.2.1 hn hz⟩
    let D := gatePivots l
    let w := reducedColumn D e (p*q)
    let ok (n : ℕ) := ∃ t : Finset ℝ, s⊆t ∧ Known t w ∧ t.card ≤ s.card+n
    have meet {a b : ℕ} (h₁ : ok a) (h₂ : ok b) : ok (min a b) := by
      rw [min_def];split <;> assumption
    have upper : ok (ForcedHigh.price D a b z) := by
      apply meet
      · obtain ⟨t,ht,hf,hc⟩ := charged_product hg hr hp hq ha hb hz.le
        exact ⟨t,ht,(hr.mono ht).pay_product hf,by simpa only [D,Nat.add_assoc] using hc⟩
      have hh := hr.pay_rows hg prev.program (show SameRow V a p from ⟨hp.mem,hp.monic,ha⟩)
        (show SameRow V b q from ⟨hq.mem,hq.monic,hb⟩) rfl hw hd he
      exact ⟨_,incl_record ..,hh,record_size ..⟩
    have lower (v : ℕ) (hv : v≤z) : ok (best D a b z v) := by
      induction v with
      | zero => exact upper
      | succ v ih =>
        exact meet (cut_column hg hr hp hq ha hb hz (by omega)) (ih (by omega))
    have all (cuts : List ℕ) : ok (bounds D a b z cuts) := by
      induction cuts with
      | nil => exact lower z le_rfl
      | cons u _ ih =>
        exact meet (pack_column hg hr hp hq ha hb hm.2.2.2.1 hn hz u)
          (meet (original_column prev hg hr hp hq ha hb hm.2.2.2.1 hn hz u) ih)
    obtain ⟨t,ht,hc,hc'⟩ := all (rowDegrees D a b ++ degrees D a b)
    exact ⟨_,t,hs,(hr.mono ht).with_column hc z, by
      change t.card ≤ total l + charge D a b z
      change t.card ≤ s.card + charge D a b z at hc'
      omega⟩


theorem ceiling {l : GateWord} {V : Reg} {a b z : ℕ} (hl : GateHistory l V)
    (hm : Move (gatePivots l) a b z) : charge (gatePivots l) a b z ≤ 2*l.length := by
  let D := gatePivots l
  have early (n : ℕ) : best D a b z n ≤ ForcedHigh.price D a b z := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (min_le_right ..).trans ih
  have cuts (v : List ℕ) : bounds D a b z v ≤ best D a b z z := by
    induction v with
    | nil => exact le_rfl
    | cons u ls ih => exact (min_le_right ..).trans ((min_le_right ..).trans ih)
  have h' := distinct_row_price D a b z
  have h₁ := hl.low_count hm.1 (hm.2.2.1.trans_le hm.2.2.2.1)
  have h₂ := hl.low_count hm.2.1 hm.2.2.1
  change (lowInputs D a).card≤l.length at h₁
  change (lowInputs D b).card≤l.length at h₂
  exact (cuts _).trans ((early _).trans ((min_le_left ..).trans (by omega)))

def room (l : GateWord) (r : ℕ) : Prop :=
  56 ≤ gateHeight (gatePivots l) * 2^r ∧ l.length^2 ≤ total l + l.length + 9

theorem prefix_budget {l : GateWord} {V : Reg} {a b z rem : ℕ} (h : GateHistory l V)
    (hm : Move (gatePivots l) a b z) (hnext : room ((a,b,z)::l) rem) : room l (rem+1) := by
  obtain ⟨hd,hk⟩ := hnext
  rw [gatePivots] at hd
  rw [total,List.length_cons,add_sq] at hk
  refine ⟨?_,by have := ceiling h hm;omega⟩
  rw [pow_succ',←mul_assoc];exact hd.trans (Nat.mul_le_mul_right _ hm.doubles)

theorem original_eight {V : Reg} {p : ℝ[X]} (H : Program initial 8 V) (hp : p∈V)
    (hd : p.natDegree=56) (hi : AlgebraicIndependent ℚ (fun i : Fin 57 => p.coeff i.val)) :
    ∃ a b z l, GateHistory ((a,b,z)::l) V ∧ l.length=7 ∧ z≤56 ∧
      legal ((a,b,z)::l) ∧ room ((a,b,z)::l) 0 ∧ 56∈gatePivots ((a,b,z)::l) ∧
      57≤total ((a,b,z)::l)+((gatePivots ((a,b,z)::l)).filter (fun i => i≤56)).card := by
  obtain ⟨a,b,z,l,hh,hlen,hz,_,_,_⟩ := RealHistory.original_program_history56 H hp hd hi
  obtain ⟨hf,hl⟩ := exact_budget hh
  obtain ⟨h₁,h₂⟩ := RealHistory.actual_end_test hf hp hd (by decide) hi
  refine ⟨a,b,z,l,hh,hlen,hz,hl,?_,h₁,h₂⟩
  constructor
  · rw [pow_zero,mul_one]
    exact Finset.le_sup (f:=id) h₁
  have hc := Finset.card_filter_le (gatePivots ((a,b,z)::l)) (fun i => i≤56)
  rw [hh.card,List.length_cons,hlen] at hc
  rw [List.length_cons,hlen]
  omega

#print axioms exact_budget
#print axioms prefix_budget
#print axioms original_eight
end
end MF25.ChapterSix.MainBudget
