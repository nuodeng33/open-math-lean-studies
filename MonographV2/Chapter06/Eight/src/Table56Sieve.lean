import TransparentBudget
import GramTail
namespace MF25.ChapterSix.Table56
open StructureCompetition.PencilSelection MF25.ChapterSix.MainBudget MF25.ChapterSix.RealHistory
open scoped Polynomial
def stepSet (r : ℕ) (D : Finset ℕ) (a b : ℕ) : Finset ℕ :=
  if r=0 ∧ 56∉D then {56} else if a+b∈D then Finset.range (a+b) else {a+b}
theorem step_mem {D a b z r} (hm : Move D a b z) (h₀ : r=0 → 56∈insert z D) :
    z∈stepSet r D a b := by
  obtain ⟨_,_,_,_,hz,hb,ht,_⟩ := hm
  unfold stepSet;split
  next h => exact Finset.mem_singleton.mpr ((Finset.mem_insert.mp (h₀ h.1)).resolve_right h.2).symm
  split
  next hh => exact Finset.mem_range.mpr (lt_of_le_of_ne hb (fun he=>hz (he.symm ▸ hh)))
  next hh => exact Finset.mem_singleton.mpr (ht.resolve_right hh)

def gatesPossible : GateWord → Bool
  | [] => true
  | (a,b,z)::l => decide (candidate (second (gatePivots l) a b) z) && gatesPossible l

theorem gp_of_legal {l : GateWord} (h : legal l) : gatesPossible l=true := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rcases g with ⟨a,b,z⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (admit_shape h.2),ih h.1⟩

def lastBound : GateWord → Prop
  | (A,B,_)::(_,_,z)::l => A<z → B<z →
       57≤cash l+8+(if 56<gateHeight (gatePivots l)+gateHeight (gatePivots l) then 21 else 22)
  | _ => True
instance (l : GateWord) : Decidable (lastBound l) := by cases l with
  | nil => exact isTrue trivial
  | cons g l =>
    cases l with
    | nil => exact isTrue trivial
    | cons j l => rcases g with ⟨a,b,z⟩;rcases j with ⟨x,y,w⟩;unfold lastBound;infer_instance

def endOK (S : Finset GateWord) (l : GateWord) : Prop :=
  l∈S ∨ ¬(56∈gatePivots l ∧
    57≤gateSpent l+((gatePivots l).filter fun i=>i≤56).card ∧
    gatesPossible l=true ∧ lastBound l ∧
    57≤cash l+((gatePivots l).filter fun i=>i≤56).card)
instance (S : Finset GateWord) (l : GateWord) : Decidable (endOK S l) := by unfold endOK;infer_instance
instance (l : GateWord) (r : ℕ) : Decidable (Room56 l r) := by unfold Room56; infer_instance
def sieve (S : Finset GateWord) : ℕ → GateWord → Bool
  | 0,l => decide (endOK S l)
  | r+1,l => decide (∀ a∈gatePivots l, ∀ b∈gatePivots l, 0<b → b≤a →
    ∀ z∈stepSet r (gatePivots l) a b, (r=0 → z≤56) →
    DropTest (gatePivots l) a b z → Room56 ((a,b,z)::l) r → sieve S r ((a,b,z)::l)=true)

theorem reaches {l : GateWord} {V : Reg} (h : GateHistory l V) {S : Finset GateWord}
    {r : ℕ} (whole : sieve S 8 []=true) (len : r+l.length=8) (room : Room56 l r)
    (end₀ : r=0 → 56∈gatePivots l)
    (last : r=0 → ∀ a b z l', l=(a,b,z)::l' → z≤56) :
    sieve S r l=true := by
  induction h generalizing r with
  | start => rw [List.length_nil,Nat.add_zero] at len;exact len.symm ▸ whole
  | push pv _ _ _ _ _ hm _ ih =>
    rw [List.length_cons] at len
    have prior := ih (r:=r+1) (by omega) (pre_room pv hm room)
      (by intro hz;omega) (by intro hz;omega)
    rw [sieve,decide_eq_true_eq] at prior
    exact prior _ hm.1 _ hm.2.1 hm.2.2.1 hm.2.2.2.1 _ (step_mem hm end₀)
      (fun hz=>last hz _ _ _ _ rfl) hm.2.2.2.2 room

theorem complete {V : Reg} {p : ℝ[X]} (hist : Program initial 8 V) (hp:p∈V)
    (hd : p.natDegree=56) (hi : AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val))
    {S : Finset GateWord} (whole : sieve S 8 []=true) :
    ∃ l∈S, GateHistory l V := by
  obtain ⟨a,b,z,l,h,hlen,hz,hr,hpiv,weak⟩ := original_program_history56 hist hp hd hi
  have re := reaches h (r:=0) whole (by simp [hlen]) hr (fun _=>hpiv) (by
    intro _ _ _ _ _ eq;cases eq;exact hz)
  rw [sieve,decide_eq_true_eq] at re
  rcases re with mem|impos
  · exact ⟨_,mem,h⟩
  exfalso;apply impos
  obtain ⟨fund,leg⟩ := (exact_budget h)
  refine ⟨hpiv,weak,gp_of_legal leg,?_,?_⟩
  · cases l with
    | nil => simp at hlen
    | cons g ll =>
      obtain ⟨u,v,w⟩:=g
      change a<w → b<w → 57≤cash ll+8+_
      rw [cash_eq]
      exact fun hu hv=> GramTail.two_last h (by simp at hlen;omega) hu hv hp hd hi
  rw [cash_eq]
  exact (actual_end_test fund hp hd (by decide) hi).2
#print axioms complete
end MF25.ChapterSix.Table56
