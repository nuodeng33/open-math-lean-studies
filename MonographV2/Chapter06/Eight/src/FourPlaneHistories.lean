import OriginalHistory56
/-! EIGHT-FLAGS §3: for an actual (8,6) two-pivot extension after the quartic,
count the whole reduced plane, not its two consecutive product certificates. -/
namespace MF25.ChapterSix.RealHistory
open Polynomial StructureCompetition.PencilSelection Submodule Module
open scoped Polynomial
noncomputable section
def e4s : GateWord := [(2,2,4),(1,1,2)]
def e8s : GateWord := (4,4,8)::e4s
def e6s (a b : ℕ) : GateWord := (a,b,6)::e8s
private def d46 : Finset ℕ := {0,1,2,4,6,8}
private theorem piv46 (a b : ℕ) : gatePivots (e6s a b) = d46 := by change gatePivots (e6s 0 0) = d46; decide
private theorem witnesses8 {V : Reg} {l : GateWord} (h : GateHistory ((4,4,8)::l) V) :
    ∃ f g : ℝ[X], f∈V ∧ g∈V ∧ f.Monic ∧ g.Monic ∧ f.natDegree=4 ∧ g.natDegree=4 ∧ f*g∈V := by
  cases h with
  | push _ hf hg hd₁ hd₂ _ _ _ =>
    exact ⟨_,_,old_mem hf.mem,old_mem hg.mem,hf.monic,hg.monic,hd₁,hd₂,new_mem _ _⟩

private theorem witnesses46 {V : Reg} {a b : ℕ} (h : GateHistory (e6s a b) V) :
    ∃ f g : ℝ[X], f∈V ∧ g∈V ∧ f.Monic ∧ g.Monic ∧ f.natDegree=4 ∧ g.natDegree=4 ∧ f*g∈V := by
  cases h with
  | push prev _ _ _ _ _ _ _ =>
    obtain ⟨f,g,hf,hg,hf',hg',hdf,hdg,hm⟩ := witnesses8 prev
    exact ⟨f,g,old_mem hf,old_mem hg,hf',hg',hdf,hdg,old_mem hm⟩

private theorem slope46 {V : Reg} {a b : ℕ} (h : GateHistory (e6s a b) V)
    {e : ℕ→ℝ[X]} (hg : GateRows V d46 e) :
    (e 8).coeff 7 = 2 * (e 4).coeff 3 := by
  obtain ⟨f,g,hf,hh,hm,hg',hd,hd',hfg⟩ := witnesses46 h
  have hi : 4∈d46 := by decide
  have hk : previous d46 4=2 := by decide
  have hs := aligned_mul (i:=1) (j:=1) (by decide) (by decide)
    (hg.align4 hi hk hf hd.le) (hg.align4 hi hk hh hd'.le)
  have fq : SameRow V 8 (f*g) := ⟨hfg,hm.mul hg',by rw [hm.natDegree_mul hg',hd,hd']⟩
  have he := (hg.column (by decide : 8∈d46)).difference fq hg
  rw [show previous d46 8=6 by decide] at he
  have hx := coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 6<7))
  rw [coeff_sub,sub_eq_zero] at hx
  have hz := (aligned_iff.mp hs).2
  change (f*g).coeff 7 = ((2:ℕ):ℝ) * (e 4).coeff 3 * (f*g).coeff 8 at hz
  rw [fq.top,mul_one] at hz
  exact hx.trans hz

private def marks (e : ℕ→ℝ[X]) : Finset ℝ :=
  {(e 4).coeff 3,(e 6).coeff 3,(e 6).coeff 5,(e 8).coeff 3,(e 8).coeff 5}

private theorem marks_size (e : ℕ→ℝ[X]) : (marks e).card≤5 := by
  unfold marks
  calc _ ≤ _ := Finset.card_insert_le ..
       _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le ..) 1
       _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le ..) 1) 1
       _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le ..) 1) 1) 1
       _ = _ := by simp

private theorem save46 {V : Reg} {a b : ℕ} (h : GateHistory (e6s a b) V)
    {e : ℕ→ℝ[X]} (hg : GateRows V d46 e) : Recorded (marks e) d46 e := by
  intro i hi j
  by_cases hj : j∈d46
  · rw [hg.diagonal i hi j hj]
    split <;> simp
  by_cases hb : i<j
  · rw [coeff_eq_zero_of_natDegree_lt ((hg.bound i hi).trans_lt hb)]
    exact (scalars _).zero_mem
  have h8 : i≤8 := by
    simp only [d46,Finset.mem_insert,Finset.mem_singleton] at hi
    omega
  have h7 : (e 8).coeff 7 ∈ scalars (marks e) := by
    rw [slope46 h hg]
    exact (scalars _).mul_mem (by norm_num) (scalar_recorded (by simp [marks]))
  have H : i=4 ∧ j=3 ∨ i=6 ∧ (j=3 ∨ j=5) ∨ i=8 ∧ (j=3 ∨ j=5 ∨ j=7) := by
    simp only [d46,Finset.mem_insert,Finset.mem_singleton] at hi hj
    omega
  rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩ <;>
    first | exact h7 | exact scalar_recorded (by simp [marks])

theorem saved_plane_funding {V : Reg} {a b : ℕ} (h : GateHistory (e6s a b) V) :
    Funded V (gatePivots (e6s a b)) 5 := by
  obtain ⟨e,_,hg,_,_⟩ := h.funded
  rw [piv46] at hg ⊢
  exact ⟨e,marks e,hg,save46 h hg,marks_size e⟩

private theorem actual_new_pivot_unique {D : Finset ℕ} {V : Reg} {k k' z z' : ℕ}
    (h : Funded V (insert z D) k) (h' : Funded V (insert z' D) k')
    (hn : z' ∉ D) : z'=z := by
  obtain ⟨e,_,g,_,_⟩ := h
  obtain ⟨e',_,g',_,_⟩ := h'
  have c := g'.column (Finset.mem_insert_self z' D)
  have hi := g.shape _ c.mem c.normal.ne_zero
  rw [c.degree] at hi
  exact (Finset.mem_insert.mp hi).resolve_right hn

def suffixCharge : GateWord → GateWord → ℕ
  | [],_ => 0
  | (a,b,z)::s,l => suffixCharge s l + gatePrice (gatePivots (s++l)) a b z

/-- Propagate a stronger funding receipt through an *actual* fixed continuation.
The pivot returned by the fresh step is the original pivot by uniqueness. -/
theorem continue_funding (s l : GateWord) {k : ℕ}
    (hprefix : ∀ V, GateHistory l V → Funded V (gatePivots l) k) {V : Reg}
    (h : GateHistory (s++l) V) :
    Funded V (gatePivots (s++l)) (k+suffixCharge s l) := by
  induction s generalizing V with
  | nil => exact hprefix V h
  | cons x s ih =>
    obtain ⟨a,b,z⟩ := x
    cases h with
    | push prev hf hg ha hb hn step paid =>
      have h₀ := ih prev
      obtain ⟨z',hm,hf'⟩ := h₀.step prev.program hf hg (by rw [ha,hb]; exact step.2.2.2.1) hn
      rw [ha,hb] at hm hf'
      have hu := actual_new_pivot_unique paid hf' hm.2.2.2.2.1
      subst z'
      simpa only [List.cons_append,suffixCharge,gatePivots,Nat.add_assoc] using hf'

def tail33 : GateWord := [(32,24,56),(16,16,24),(16,16,32),(8,8,16)]
def tail50 : GateWord := [(28,28,56),(14,14,22),(14,14,28),(8,6,14)]
inductive LostQuarticPlane : GateWord → Prop where
  | row33 : LostQuarticPlane (tail33 ++ e6s 4 4)
  | row34 : LostQuarticPlane (tail33 ++ e6s 4 2)
  | row50 : LostQuarticPlane (tail50 ++ e6s 4 4)
  | row51 : LostQuarticPlane (tail50 ++ e6s 4 2)

/-- For all four literal eight-gate histories from EIGHT-FLAGS §3 the 57 output
coordinates cannot be algebraically independent. This is not a no-solution claim. -/
theorem four_plane_histories_no_independent_output {V : Reg} {l : GateWord}
    (hl : LostQuarticPlane l) (hg : GateHistory l V) {p : ℝ[X]} (hp : p∈V)
    (hd : p.natDegree=56) : ¬AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val) := by
  intro hi
  have bad (s : GateWord) (b : ℕ) (h : GateHistory (s++e6s 4 b) V)
      (loss : 5+suffixCharge s (e6s 4 b) + ((gatePivots (s++e6s 4 b)).filter (fun i=>i≤56)).card < 57) : False := by
    have hg' := continue_funding s (e6s 4 b) (k:=5) (fun _ h=>saved_plane_funding h) h
    exact (not_le.mpr loss) (actual_end_test hg' hp hd (by decide) hi).2
  cases hl with
  | row33 => exact bad _ _ hg (by decide +kernel)
  | row34 => exact bad _ _ hg (by decide +kernel)
  | row50 => exact bad _ _ hg (by decide +kernel)
  | row51 => exact bad _ _ hg (by decide +kernel)

#print axioms saved_plane_funding
#print axioms continue_funding
#print axioms four_plane_histories_no_independent_output
end
end MF25.ChapterSix.RealHistory
