import JetWords.Trace
namespace JetWords
noncomputable section

variable {m : Layout}

def Row.Valid (r : Row) (v : X m → ℝ) (u : Fin m.k → ℝ) (z : ℝ) : Prop :=
  ∃ j : Jet m, r.c = j.c ∧ r.a = j.encode.a ∧ r.q = j.encode.q ∧
    (∀ l, |j.a l| ≤ r.weight*limit) ∧ (∀ l, |j.q l| ≤ r.weight*limit) ∧
    j.value v u = (scale:ℝ) * z

theorem row_zero (v : X m → ℝ) (u : Fin m.k → ℝ) : startRow.Valid v u 0 := by
  refine ⟨⟨0, fun _ => 0, fun _ => 0⟩,?_⟩
  simp [startRow,Jet.encode,word,Jet.value,dot]

def weigh (a : ℤ) (x : Jet m) : Jet m := ⟨a*x.c,fun i => a*x.a i,fun i => a*x.q i⟩

theorem value_weigh (a : ℤ) (x : Jet m) (v : X m → ℝ) (u : Fin m.k → ℝ) :
    (weigh a x).value v u = (a:ℝ)*x.value v u := by
  simp only [Jet.value,weigh,dot_entry_scale,Int.cast_mul]
  ring

theorem row_next {v : X m → ℝ} {u : Fin m.k → ℝ} (a : ℤ) {j : Jet m} {y : ℝ}
    (hj : j.Good) (hy : j.value v u = (scale:ℝ) * y) {r : Row} {z : ℝ} (hr : r.Valid v u z) :
    (rowAdd a j.encode r).Valid v u ((a:ℝ) * y + z) := by
  obtain ⟨x,rc,ra,rq,la,lq,e⟩ := hr
  have bound {s t : ℤ} (hs : |s| ≤ r.weight*limit) (ht : |t| ≤ limit) :
      |s + a*t| ≤ (r.weight+|a|)*limit := by
    rw [add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add hs (mul_le_mul_of_nonneg_left ht (abs_nonneg _))
  refine ⟨addJet x (weigh a j),?_,?_,?_,?_,?_,?_⟩
  · simp only [rowAdd,rc,Jet.encode,addJet,weigh]
  · simp only [rowAdd,ra,Jet.encode,addJet,weigh,word_add,word_scale]
  · simp only [rowAdd,rq,Jet.encode,addJet,weigh,word_add,word_scale]
  · exact fun i => bound (la i) ((jet_entry hj).2.1 i)
  · exact fun i => bound (lq i) ((jet_entry hj).2.2 i)
  · rw [value_plus,e,value_weigh,hy]; ring

theorem valid_fold {v : X m → ℝ} {u : Fin m.k → ℝ} {y : ℕ → ℝ} {s : State}
    (rep : Represents s v u y) (e : ℕ → ℕ) (wt : ℕ → ℤ) (js : List ℕ)
    (hn : ∀ j ∈ js, e j < s.count) :
    (js.foldr (fun j r => rowAdd (wt j) (s.atIndex (e j)) r) startRow).Valid v u
      ((js.map fun j => (wt j:ℝ) * y (e j)).sum) := by
  induction js with
  | nil => exact row_zero _ _
  | cons j js ih =>
    obtain ⟨x,hx,hg,_,he⟩ := rep (e j) (hn j (List.mem_cons_self))
    rw [List.foldr_cons, List.map_cons, List.sum_cons, hx]
    exact row_next _ hg he (ih (fun i hi => hn i (List.mem_cons_of_mem j hi)))

theorem valid_accumulate {v : X m → ℝ} {u : Fin m.k → ℝ} {y : ℕ → ℝ} {s : State}
    (rep : Represents s v u y) (d : Test) (ends : Array ℕ) (i : ℕ)
    (hn : ∀ j < d.arity, ends.getD j 0 < s.count) :
    (d.accumulate s ends i).Valid v u
      (∑ j : Fin d.arity, (d.weight i j:ℝ)*y (ends.getD j.val 0)) := by
  have h := valid_fold rep (fun j => ends.getD j 0) (d.weight i) (List.range d.arity)
    (fun j hj => hn j (List.mem_range.mp hj))
  rw [← List.sum_toFinset _ (List.nodup_range : (List.range d.arity).Nodup),
    List.toFinset_range,← Fin.sum_univ_eq_sum_range] at h
  exact h

#print axioms valid_accumulate
end
end JetWords
