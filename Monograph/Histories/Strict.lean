module

public import Histories.Updates
public import Histories.Cover

/-! A parameter bound for each strictly growing history, including the exceptional 6 × 6 step. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic SparseGate Classify32
noncomputable section


def additional (ds : Degrees) (i j : ℕ) : ℕ :=
  min ((i-1)+(j-1))
    (gaps (if i=1 then shortHeight ds j else changeHeight ds i j) ds).card

def charge (ds : Degrees) (a b : ℕ) : ℕ :=
  if ds=sixProfile ∧ a=6 ∧ b=6 then 5
  else additional ds (ds.idxOf a) (ds.idxOf b)

/-- Includes the final readout, with one parameter for the constant. -/
def price : Degrees → History → ℕ
  | ds, [] => ds.length
  | ds, (a,b)::h => charge ds a b + price (extendDegrees ds a b) h

variable {α : Type} [Fintype α] {ds : Degrees} {a b : ℕ} {h : History}

theorem choose_update (bs : Basis α) (hr : Growing ds a b) :
    ∃ (β : Type) (inst : Fintype β) (cs : Basis β), Update bs ds a b cs ∧
      @Fintype.card β inst = Fintype.card α + charge ds a b := by
  unfold charge
  split
  next he =>
    obtain ⟨rfl,rfl,rfl⟩ := he
    refine ⟨_,inferInstance,_,special_update bs,?_⟩
    have hg : (gaps 8 sixProfile).card = 4 := by decide
    simp [SpecialArgs,hg]
  next =>
    unfold additional
    rcases le_total ((ds.idxOf a-1)+(ds.idxOf b-1))
      (gaps (if ds.idxOf a=1 then shortHeight ds (ds.idxOf b)
        else changeHeight ds (ds.idxOf a) (ds.idxOf b)) ds).card with le|le
    · rw [min_eq_left le]
      exact ⟨_,inferInstance,_,raw_update bs hr,by simp [New]⟩
    rw [min_eq_right le]
    split
    next hi => exact ⟨_,inferInstance,_,short_update bs hr hi,by simp [ShortArgs]⟩
    next => exact ⟨_,inferInstance,_,sparse_update bs hr,by simp [GapArgs]⟩

theorem strict_cover (bs : Basis α) (s : Strict ds h) :
    Covered (Fintype.card α + price ds h) (From bs ds h) := by
  induction h generalizing α ds with
  | nil =>
    by_cases hc : ∃ u, Compatible (spec u bs) ds
    · obtain ⟨u,c⟩ := hc
      refine Covered.of_basis bs ?_ ?_
      · rw [price,c.length_eq,length_spec,Nat.add_comm 1]
      · rintro p ⟨v,_,W,pr,hp⟩
        exact ⟨v,(walk_nil_iff.mp pr).symm ▸ hp⟩
    · exact Covered.empty fun _ hp => hc ⟨hp.choose,hp.choose_spec.1⟩
  | cons t h ih =>
    rcases t with ⟨a,b⟩
    rw [Strict] at s
    obtain ⟨β,inst,cs,step,hcard⟩ := choose_update bs s.1
    have next := ih cs s.2
    rw [hcard,Nat.add_assoc] at next
    rw [price]
    exact next.mono fun _ hp => step.next s.1.1 hp

def initial : Basis Empty := [Polynomial.X]

theorem strict_bound (s : Strict [0,1] h) :
    Covered (price [0,1] h) (Reaches (inputs ℝ) h) := by
  have hc := strict_cover initial s
  rw [Fintype.card_eq_zero,Nat.zero_add] at hc
  apply hc.mono
  intro p hp
  let u : Empty → ℝ := Empty.elim
  have e : spec u initial = [Polynomial.X] := by simp [initial,spec]
  exact ⟨u,e.symm ▸ compatible_start,e.symm ▸ hp.mono inputs_le⟩

/-- An arbitrary continuation can use all earlier basis elements. No
pivot order, linear independence or increase of degrees is assumed. -/
theorem continuation_cover (n : ℕ) (bs : Basis α) :
    Covered (Fintype.card α + genericCost n bs.length)
      (fun p => ∃ u, Computes (spanList (spec u bs)) n p) := by
  induction n generalizing α with
  | zero =>
    refine Covered.of_basis bs (by rw [genericCost]) ?_
    rintro p ⟨u,pr⟩
    cases pr with
    | finish hp => exact ⟨u,hp⟩
  | succ n ih =>
    let I := Fin (bs.length+1) × Fin (bs.length+1)
    let cs (t : I) := addGate bs t.1 t.2
    let part (t : I) (p : Poly) := ∃ w, Computes (spanList (spec w (cs t))) n p
    refine Covered.cases part (fun t => ?_) ?_
    · apply (ih (cs t)).weaken
      have hlen : (cs t).length = bs.length + 1 := by simp [cs,addGate,liftBasis]
      rw [hlen,genericCost]
      simp only [New,Fintype.card_sum,Fintype.card_fin]
      have hi := t.1.isLt
      have hj := t.2.isLt
      omega
    · rintro p ⟨u,run⟩
      cases run with
      | @gate V _ _ f g hf hg rest =>
        obtain ⟨i,hi,a,b,xs,hx,ef⟩ := repr_factor hf
        obtain ⟨j,hj,c,d,ys,hy,eg⟩ := repr_factor hg
        have sub := include_product hi hj a b c d xs ys ef eg
        rw [length_spec] at hi hj
        obtain ⟨w,hw⟩ := gate_reproduces bs i j u xs ys hx hy
        let t : I := (⟨i,by omega⟩,⟨j,by omega⟩)
        refine ⟨t,w,?_⟩
        change Computes (spanList (spec w (addGate bs i j))) n p
        rw [hw]
        exact rest.linearImage (AlgHom.id ℝ ℝ[X]) _ (fun _ h => sub h)

end
end MultiplicationBudget.Histories
