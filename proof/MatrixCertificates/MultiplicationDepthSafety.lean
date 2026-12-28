module

public import MatrixCertificates.MultiplicationWordDepth

@[expose] public section

namespace MultiplicationBudget.Classify32
open Polynomial MultiplicationBudget.Normal HighStrip Symbolic
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

def depthOK : ℕ → List ℕ → List ℕ → Bool
  | 0,_,lev => decide (maxOrd lev≤4)
  | n+1,ds,lev =>
    if 2^(n+1)*maxOrd lev≤4 then true else
    (List.range ds.length).all fun i => (List.range ds.length).all fun j =>
      let d := PivotCount.deg ds ⟨i,j⟩
      let w := accessible lev i + accessible lev j
      if 2^n*max (ds.getLast?.getD 0) d < 32 ∨ 2^n*max w (maxOrd lev) ≤ 4 then true
      else if n=0 ∧ 32<d ∧ ds.getLast?.getD 0≤32 ∧ maxOrd lev≤4 then true
      else if ds.getLast?.getD 0 < d then depthOK n (ds++[d]) (w::lev) else false

private theorem discard_latest {bs : List ℝ[X]} {ds : List ℕ} {q p : ℝ[X]}
    (comp : Compatible bs ds) (ceiling : ds.getLast?.getD 0≤32)
    (height : 32 < q.natDegree) (degree : p.natDegree=32)
    (hp : p∈spanList (q::bs)) : p ∈ spanList bs := by
  obtain ⟨v,hv,t,ht,eq⟩ := Submodule.mem_sup.mp hp
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp ht
  by_cases zero : a=0
  · rw [←eq,zero,zero_smul,add_zero]
    exact hv
  · have da : (a • q).natDegree=q.natDegree := by rw [smul_eq_C_mul,natDegree_C_mul zero]
    have lt : v.natDegree<(a • q).natDegree := by rw [da];exact (comp.span_degree_le hv).trans_lt (ceiling.trans_lt height)
    rw [←eq,natDegree_add_eq_right_of_natDegree_lt lt,da] at degree
    omega

private theorem augmented_bound {bs : List ℝ[X]} {ds : List ℕ} (c : Compatible bs ds)
    (q p : ℝ[X]) (hp : p∈spanList (q::bs)) : p.natDegree ≤ max (ds.getLast?.getD 0) q.natDegree := by
  obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp hp
  obtain ⟨t,et⟩ := Submodule.mem_span_singleton.mp hb
  rw [←e,←et]
  exact (natDegree_add_le a (t • q)).trans (max_le_max (c.span_degree_le ha) (natDegree_smul_le t q))

theorem depth_sound (n : ℕ) {g h : ℝ[X]} :
    ∀ {bs : List ℝ[X]} {ds lev : List ℕ} {V : Space ℝ} {p : ℝ[X]},
      Compatible bs ds → Ordinary g h bs lev → V ≤ spanList bs →
      Computes V n p → p.natDegree=32 → depthOK n ds lev=true → p∈quartic g h := by
  induction n with
  | zero =>
    intro bs ds lev V p _ grade inc prog _ ok
    change p∈WS g h 4
    cases prog with | finish hp =>
      exact wmono (g:=g) (h:=h) (of_decide_eq_true ok : maxOrd lev≤4) (ord_span grade (inc hp))
  | succ n ih =>
    intro bs ds lev V p comp grade inc prog ep ok
    change p∈WS g h 4
    by_cases easy : 2^(n+1)*maxOrd lev≤4
    · exact wmono (g:=g) (h:=h) easy (remaining_ordinary prog (inc.trans (ord_span grade)))
    rw [depthOK,ite_eq_right easy,List.all_eq_true] at ok
    cases prog with
    | @gate V _ _ f g' hf hg rest =>
      obtain ⟨i,hi,a,b,xs,_,ef⟩ := repr_factor (inc hf)
      obtain ⟨j,hj,c,d,ys,_,eg⟩ := repr_factor (inc hg)
      let q := Normal.factor bs i xs*Normal.factor bs j ys
      let d' := PivotCount.deg ds ⟨i,j⟩
      let w := accessible lev i+accessible lev j
      have inc' : V ⊔ Submodule.span ℝ {f*g'} ≤ spanList (q::bs) :=
        (sup_le_sup_right inc _).trans (include_product hi hj a b c d xs ys ef eg)
      have dq : q.natDegree=d' := comp.product_degree hi hj _ _
      have oq : q ∈ WS g h w := wmul (ordinary_factor grade i xs) (ordinary_factor grade j ys)
      have grade' : Ordinary g h (q::bs) (w::lev) := .cons oq grade
      have row := ok i (List.mem_range.mpr (by have := comp.length_eq; omega))
      rw [List.all_eq_true] at row
      have cell := row j (List.mem_range.mpr (by have := comp.length_eq; omega))
      change (if 2^n*max (ds.getLast?.getD 0) d'<32 ∨ 2^n*max w (maxOrd lev)≤4 then true
        else if n=0 ∧ 32<d' ∧ ds.getLast?.getD 0≤32 ∧ maxOrd lev≤4 then true
        else if ds.getLast?.getD 0<d' then depthOK n (ds++[d']) (w::lev) else false)=true at cell
      split at cell
      next h =>
        rcases h with impossible|good
        · have dp := remaining_bound rest (max (ds.getLast?.getD 0) d') (fun e he=>by
            rw [←dq]
            exact augmented_bound comp q e (inc' he))
          omega
        · have target := @ord_span g h (q::bs) (w::lev) grade'
          rw [show maxOrd (w::lev)=max w (maxOrd lev) from rfl] at target
          have sub : V ⊔ Submodule.span ℝ {f*g'} ≤ WS g h (max w (maxOrd lev)) :=
            inc'.trans target
          exact wmono (g:=g) (h:=h) good (remaining_ordinary rest sub)
      next hn =>
        split at cell
        next z =>
          obtain ⟨rfl,high,bounded,low⟩ := z
          cases rest with | finish hp =>
            exact wmono (g:=g) (h:=h) low
              (ord_span grade (discard_latest comp bounded (dq ▸ high) ep (inc' hp)))
        next _ =>
          split at cell
          next grow => exact ih (comp.product_compat hi hj xs ys grow) grade' inc' rest ep cell
          next _ => contradiction

def highIdx (i : Fin 10) : Fin 33 := ⟨23+i.val,by omega⟩

theorem quartic_relation :
    ∃ q : Relation, q≠0 ∧ ∀ c u v w : ℝ, ∀p∈quartic (G c) (H c u v w), recorded q p := by
  obtain ⟨Q,ne,rel⟩ := high_coefficient_relation
  have inject : Function.Injective highIdx := by
    intro i j e
    have := congrArg Fin.val e
    apply Fin.ext
    change 23+i.val=23+j.val at this
    omega
  refine ⟨MvPolynomial.rename highIdx Q,?_,?_⟩
  · intro e
    exact ne (MvPolynomial.rename_injective highIdx inject (by simpa using e))
  · intro c u v w p hp
    unfold recorded
    rw [MvPolynomial.eval_rename]
    exact rel _ _ _ _ _ hp

theorem depth_accounts {α : Type} (bs : Basis α) (ds lev : List ℕ) (n : ℕ)
    (depth : depthOK n ds lev=true)
    (hs : ∀ θ, ∃ c u v w, Ordinary (G c) (H c u v w) (spec θ bs) lev) :
    Accounts bs ds n := by
  obtain ⟨q,ne,rel⟩ := quartic_relation
  refine ⟨q,ne,?_⟩
  intro θ V p comp inc prog deg
  obtain ⟨c,u,v,w,good⟩ := hs θ
  exact Or.inr (rel c u v w p (depth_sound n comp good inc prog deg depth))

theorem depth_add {α : Type} {bs : Basis α} {lev : List ℕ} {i j : ℕ}
    (hs : ∀ θ, ∃ c u v w, Ordinary (G c) (H c u v w) (spec θ bs) lev) :
    ∀ θ, ∃ c u v w, Ordinary (G c) (H c u v w) (spec θ (addGate bs i j))
       ((accessible lev i+accessible lev j)::lev) := by
  intro θ
  rw [spec_addGate]
  obtain ⟨c,u,v,w,ok⟩ := hs (θ ∘ Sum.inl)
  exact ⟨c,u,v,w,.cons (wmul (ordinary_factor ok _ _) (ordinary_factor ok _ _)) ok⟩

theorem octic_depth (θ : Fin 4 → ℝ) : ∃ c u v w,
    Ordinary (G c) (H c u v w) (spec θ octicBasis) [1,1,1,1] := by
  rw [spec_octic]
  exact ⟨_,_,_,_,prefix_levels ..⟩

end
end MultiplicationBudget.Classify32
