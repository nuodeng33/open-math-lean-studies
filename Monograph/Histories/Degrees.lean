module

public import Histories.Run

/-! Recovery of factor indices from actual positive degrees. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic SparseGate
noncomputable section


abbrev Degrees := List ℕ

def peak (ds : Degrees) := ds.getLast?.getD 0
def extendDegrees (ds : Degrees) (a b : ℕ) := ds ++ [a+b]

def Growing (ds : Degrees) (a b : ℕ) : Prop :=
  0 < a ∧ a ≤ b ∧ a ∈ ds ∧ b ∈ ds ∧ peak ds < a+b

instance (ds : Degrees) (a b : ℕ) : Decidable (Growing ds a b) := by
  unfold Growing
  infer_instance

def Strict : Degrees → History → Prop
  | _, [] => True
  | ds, (a,b)::h => Growing ds a b ∧ Strict (extendDegrees ds a b) h

instance strictDec (ds : Degrees) (h : History) : Decidable (Strict ds h) := by
  induction h generalizing ds with
  | nil => rw [Strict]; infer_instance
  | cons t h ih =>
    rcases t with ⟨a,b⟩
    rw [Strict]
    let := ih (extendDegrees ds a b)
    infer_instance

variable {ds : Degrees} {bs : List Poly} {a b i j : ℕ} {V W : State} {h : History}

theorem compatible_nodup (c : Compatible bs ds) : ds.Nodup := by
  induction c with
  | nil => simp
  | @cons bs ds c f _ hg ih =>
    rw [List.nodup_append]
    refine ⟨ih,by simp,?_⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ne_of_lt ((c.mem_le_last hx).trans_lt hg)

lemma slot_valid (c : Compatible bs ds) (ha : a ∈ ds) :
    ds.idxOf a ≤ bs.length := by
  have h := List.idxOf_lt_length_iff.mpr ha
  rw [c.length_eq] at h
  omega

lemma slot_degree (ha : a ∈ ds) : ds[ds.idxOf a]?.getD 0 = a := by
  have h := List.idxOf_lt_length_iff.mpr ha
  rw [List.getElem?_eq_getElem h,Option.getD_some,List.getElem_idxOf h]

/-- A zero leading scalar could lose a pivot, so we extract the chosen
index only after proving positivity of the actual operand degree. -/
theorem factor_at_degree {f : Poly} (c : Compatible bs ds) (hf : f ∈ spanList bs)
    (hd : f.natDegree=a) (ha : 0 < a) :
    ∃ x y : ℝ, ∃ xs : List ℝ, xs.length=ds.idxOf a-1 ∧
      f=C x+y • Normal.factor bs (ds.idxOf a) xs := by
  obtain ⟨i,hi,x,y,xs,hl,ef⟩ := repr_factor hf
  have hne : y ≠ 0 := by
    intro hy
    rw [ef,hy,zero_smul,add_zero,natDegree_C] at hd
    omega
  have hp : 0 < natDegree (y • Normal.factor bs i xs) := by
    by_contra! h
    have u := natDegree_add_le (C x) (y • Normal.factor bs i xs)
    rw [←ef,hd,natDegree_C] at u
    omega
  have he : ds[i]?.getD 0 = a := by
    rw [ef,natDegree_add_eq_right_of_natDegree_lt (by simpa using hp :
      (C x).natDegree < (y • Normal.factor bs i xs).natDegree),
      smul_eq_C_mul,natDegree_C_mul hne,(c.factor_spec hi xs).2] at hd
    exact hd
  have hs : i < ds.length := by rw [c.length_eq]; omega
  rw [List.getElem?_eq_getElem hs,Option.getD_some] at he
  have hj : ds.idxOf a=i := by rw [←he,(compatible_nodup c).idxOf_getElem i hs]
  exact ⟨x,y,xs,by rwa [hj],by rwa [hj]⟩

def prodAt (bs : List Poly) (i j : ℕ) (xs ys : List ℝ) :=
  Normal.factor bs i xs * Normal.factor bs j ys

theorem normalized_step (run : Walk V ((a,b)::h) W) (c : Compatible bs ds)
    (inc : V ≤ spanList bs) (ha : 0 < a) :
    ∃ xs ys : List ℝ, xs.length = ds.idxOf a-1 ∧ ys.length = ds.idxOf b-1 ∧
      ∃ U, U ≤ spanList (prodAt bs (ds.idxOf a) (ds.idxOf b) xs ys :: bs) ∧
        Walk U h W := by
  obtain ⟨f,hf,g,hg,df,dg,ord,rest⟩ := walk_cons_iff.mp run
  obtain ⟨x,y,xs,hx,ef⟩ := factor_at_degree c (inc hf) df ha
  obtain ⟨z,t,ys,hy,eg⟩ := factor_at_degree c (inc hg) dg (ha.trans_le ord)
  have hi := slot_valid c (df ▸ c.span_degree_mem (inc hf))
  have hj := slot_valid c (dg ▸ c.span_degree_mem (inc hg))
  exact ⟨xs,ys,hx,hy,_,(sup_le_sup_right inc _).trans
    (include_product hi hj x y z t xs ys ef eg),rest⟩

theorem prodAt_degree (c : Compatible bs ds) (ha : a ∈ ds) (hb : b ∈ ds) (xs ys : List ℝ) :
    natDegree (prodAt bs (ds.idxOf a) (ds.idxOf b) xs ys) = a+b := by
  rw [prodAt,c.product_degree (slot_valid c ha) (slot_valid c hb),PivotCount.deg,
    slot_degree ha,slot_degree hb]

theorem compatible_product (c : Compatible bs ds) (hr : Growing ds a b) (xs ys : List ℝ) :
    Compatible (prodAt bs (ds.idxOf a) (ds.idxOf b) xs ys :: bs) (extendDegrees ds a b) := by
  obtain ⟨_,_,ha,hb,hg⟩ := hr
  have hm := ((c.factor_spec (slot_valid c ha) xs).1).mul (c.factor_spec (slot_valid c hb) ys).1
  have hd := prodAt_degree c ha hb xs ys
  rw [extendDegrees,←hd]
  exact .cons c _ hm (by rw [hd]; exact hg)

theorem compatible_correction {r : Poly} (c : Compatible bs ds)
    (hr : Growing ds a b) (xs ys : List ℝ) (h : r ∈ spanList bs) :
    Compatible ((prodAt bs (ds.idxOf a) (ds.idxOf b) xs ys-r) :: bs) (extendDegrees ds a b) := by
  obtain ⟨_,_,ha,hb,hg⟩ := hr
  have hm := ((c.factor_spec (slot_valid c ha) xs).1).mul (c.factor_spec (slot_valid c hb) ys).1
  have hd := prodAt_degree c ha hb xs ys
  rw [extendDegrees,←hd]
  exact subtract_old_compatible c hm h (by change _ < natDegree (prodAt ..); rw [hd]; exact hg)

end
end MultiplicationBudget.Histories
