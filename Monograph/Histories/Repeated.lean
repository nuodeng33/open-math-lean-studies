module

public import Histories.Delay

/-! Sharp-enough covers for all five exceptional heights, without assumptions on the degree after cancellation. -/

@[expose] public section

namespace MultiplicationBudget.Histories
open Polynomial MultiplicationBudget.Normal Symbolic Classify32 HighStrip
noncomputable section


variable {p f g : Poly} {U V Z : State} {a b d m j : ℕ}

theorem low_after_double (bd : Bound U d) (pos : 0 < d)
    (run : Walk U [(d,d),(a,b)] V) (ha : 0 < a) (small : a+b ≤ 2*d) :
    ∃ u ∈ U, ∃ v ∈ U, ∃ x ∈ U, ∃ y ∈ U, V=extend (extend U (u*v)) (x*y) := by
  obtain ⟨u,hu,v,hv,du,dv,_,run'⟩ := walk_cons_iff.mp run
  obtain ⟨x,hx,y,hy,dx,dy,ord,rest⟩ := walk_cons_iff.mp run'
  have hd : (u*v).natDegree = 2*d := by
    rw [degree_sum _ _ (by omega) (by omega),du,dv,two_mul]
  have high : d < (u*v).natDegree := by omega
  exact ⟨u,hu,v,hv,x,small_factor bd high hx (by omega),
    y,small_factor bd high hy (by omega),(walk_nil_iff.mp rest).symm⟩

theorem low_block (bd : Bound U d) (pos : 0 < d)
    (run : Walk U [(d,d),(a,b)] V) (ha : 0 < a) (small : a+b ≤ 2*d)
    (ord : U ≤ WS f g m) : V ≤ WS f g (m+m) := by
  obtain ⟨u,hu,v,hv,x,hx,y,hy,rfl⟩ := low_after_double bd pos run ha small
  have sub {r s : Poly} (hr : r ∈ U) (hs : s ∈ U) :
      Submodule.span ℝ {r*s} ≤ WS f g (m+m) := by
    apply Submodule.span_le.mpr
    rintro t ht
    rw [Set.mem_singleton_iff.mp ht]
    exact wmul (ord hr) (ord hs)
  exact sup_le (sup_le (ord.trans (wmono (by omega))) (sub hu hv)) (sub hx hy)

/-- Remove all lower-degree restrictions at the first three heights. -/
theorem early (small : a+b ≤ 2^j) (pr : Reaches (inputs ℝ) (delayed j a b) p) :
    ∃ V, Bound V (2^j) ∧ Reaches V (doubles (2^j) (5-j)) p := by
  obtain ⟨W,run,mem⟩ := pr
  obtain ⟨U,left,right⟩ := walk_append_iff.mp run
  obtain ⟨f,_,g,_,df,dg,_,tail⟩ := walk_cons_iff.mp right
  have bd : Bound U (2^j) := by simpa [doubles_length] using left.bound inputs_bound
  exact ⟨_,bd.extend_one ((natDegree_mul_le ..).trans (by rw [df,dg]; exact small)),W,tail,mem⟩

/-- On the second octic the reduced difference can be zero. All three
pivot choices, including a vanishing difference, are covered. -/
theorem double_octic (ha : 0 < a) (small : a+b ≤ 8) :
    Covered 31 (Reaches (inputs ℝ) (delayed 3 a b)) := by
  let A (i : Fin 3) (p : Poly) := ∃ z, Computes (spanList (spec z (DualEight.basis i))) 2 p
  apply Covered.cases A
  · intro i
    exact (continuation_cover 2 (DualEight.basis i)).weaken
      (by rw [DualEight.basis_length,Fintype.card_fin]; decide)
  rintro p ⟨W,run,mem⟩
  obtain ⟨U,left,right⟩ := walk_append_iff.mp run
  obtain ⟨f,hf,g,hg,df,dg,ord,tail⟩ := walk_cons_iff.mp right
  obtain ⟨θ,c,inc⟩ := octic_prefix left
  rw [spec_octic] at c inc
  let B := DualEight.base (θ 0)
  let Q := H (θ 0) (θ 1) (θ 2) (θ 3)
  have eq : Q.natDegree=8 := by
    have e := (c.factor_spec (i:=4) (by exact le_rfl) []).2
    simpa [Q,Normal.factor,linearPart] using e
  have bd : Bound (spanList B) 4 := by
    have bq : (G (θ 0)).natDegree ≤ 4 := by unfold G; compute_degree
    have bx : Bound (spanList ([X] : List Poly)) 1 := fun _ hx => compatible_start.span_degree_le hx
    have bx2 : Bound (spanList ([X^2,X] : List Poly)) 2 :=
      (bx.mono (by decide)).extend_one (by simp)
    exact (bx2.mono (by decide)).extend_one bq
  have high : 4 < Q.natDegree := by omega
  have h₁ : f ∈ spanList B := small_factor bd high (inc hf) (by omega)
  have h₂ : g ∈ spanList B := small_factor bd high (inc hg) (by omega)
  obtain ⟨i,z,sub⟩ := DualEight.cover (θ 0) (θ 1) (θ 2) (θ 3) h₁ h₂
  have le : extend U (f*g) ≤ spanList (spec z (DualEight.basis i)) :=
    (sup_le_sup_right inc _).trans sub
  exact ⟨i,z,(Reaches.mono ⟨W,tail,mem⟩ le).computes⟩

private theorem ordinary_one {k : Tag} (run : Walk U [k] V) (ord : U ≤ WS f g m) :
    V ≤ WS f g (m+m) := by
  intro x hx
  have h := remaining_ordinary (Reaches.computes ⟨V,run,hx⟩) ord
  rw [List.length_singleton,pow_one,two_mul] at h
  exact h

private theorem strip_last {c u v w : ℝ} (h : p ∈ WS (G c) (H c u v w) 4) : Strip p :=
  ⟨c,u,v,w,h⟩

theorem double_sixteen (ha : 0 < a) (small : a+b ≤ 16)
    (pr : Reaches (inputs ℝ) (delayed 4 a b) p) : Strip p := by
  obtain ⟨W,run,hp⟩ := pr
  change Walk _ (doubles 1 3 ++ ([(8,8),(a,b)] ++ [(16,16)])) _ at run
  obtain ⟨U,left,right⟩ := walk_append_iff.mp run
  obtain ⟨V,block,rest⟩ := walk_append_iff.mp right
  obtain ⟨c,u,v,w,inc⟩ := octic_state left
  have bd : Bound U 8 := by simpa [doubles_length] using left.bound inputs_bound
  have ord : U ≤ WS (G c) (H c u v w) 1 := inc.trans (ord_span (prefix_levels ..))
  have sub := low_block bd (by decide) block ha small ord
  exact strip_last (ordinary_one rest sub hp)

set_option maxHeartbeats 750000 in
theorem double_thirty_two (ha : 0 < a) (small : a+b ≤ 32)
    (pr : Reaches (inputs ℝ) (delayed 5 a b) p) : Strip p := by
  obtain ⟨W,run,hp⟩ := pr
  change Walk _ ((doubles 1 3 ++ [(8,8)]) ++ [(16,16),(a,b)]) _ at run
  obtain ⟨U,left,right⟩ := walk_append_iff.mp run
  obtain ⟨V,front,rest⟩ := walk_append_iff.mp left
  obtain ⟨c,u,v,w,inc⟩ := octic_state front
  have bd : Bound U 16 := by simpa [doubles_length] using left.bound inputs_bound
  have ord : V ≤ WS (G c) (H c u v w) 1 := inc.trans (ord_span (prefix_levels ..))
  have sub : U ≤ WS (G c) (H c u v w) 2 :=
    by simpa using ordinary_one rest ord
  exact strip_last (low_block bd (by decide) right ha small sub hp)

def delayPrice (j : ℕ) := if j≤1 then 25 else if j=2 then 28 else if j=3 then 31 else 32

theorem delay_bound (hj : j ≤ 5) (ha : 0 < a) (small : a+b ≤ 2^j) :
    Covered (delayPrice j) (Reaches (inputs ℝ) (delayed j a b)) := by
  interval_cases j
  · exact (bounded_start (d:=1) (h:=doubles 1 5) (by decide)).mono (fun _ h => early small h)
  · exact (bounded_start (d:=2) (h:=doubles 2 4) (by decide)).mono (fun _ h => early small h)
  · exact (bounded_start (d:=4) (h:=doubles 4 3) (by decide)).mono (fun _ h => early small h)
  · exact double_octic ha small
  · exact strip_cover.mono (fun _ h => double_sixteen ha small h)
  · exact strip_cover.mono (fun _ h => double_thirty_two ha small h)

end
end MultiplicationBudget.Histories
