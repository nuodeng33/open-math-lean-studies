module
public import ShellCertificate
public import ActiveBasis
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Set
variable {s r m : ℕ}
abbrev RowIndex (m s : ℕ) := Fin m ⊕ (Fin s × Bool)
def zeroRow (s : ℕ) : (Fin s → ℝ) →ₗ[ℝ] ℝ := ∑i, LinearMap.proj i
@[simp] theorem zeroRow_apply (x : Fin s → ℝ) : zeroRow s x=∑i,x i := by
  simp [zeroRow,LinearMap.sum_apply]
def srcRow (S : Finset (Fin s)) : (Fin s → ℝ) →ₗ[ℝ] ℝ := ∑i∈S, LinearMap.proj i
@[simp] theorem srcRow_apply (S : Finset (Fin s)) (x : Fin s → ℝ) : srcRow S x=∑i∈S,x i := by
  simp [srcRow,LinearMap.sum_apply]
def boxRow (j : Fin s × Bool) : (Fin s → ℝ) →ₗ[ℝ] ℝ :=
  if j.2 then LinearMap.proj j.1 else -(LinearMap.proj j.1)
def fullRows (X : Fin m → shell s r) : RowIndex m s → (Fin s → ℝ) →ₗ[ℝ] ℝ :=
  Sum.elim (fun i => srcRow (X i).val) boxRow
def rowBound : RowIndex m s → ℝ := Sum.elim (fun _=>0) (fun _=>1)
def shellPoly (X : Fin m → shell s r) := normalPoly (zeroRow s) (fullRows X) rowBound
def shellVector (S : Finset (Fin s)) : Fin s → ℝ := fun i => if i∈S then 1 else 0
def shellHull (X : Fin m → shell s r) : Set (Fin s → ℝ) :=
  convexHull ℝ (Set.range (fun j=>shellVector (X j).val))
theorem shellPoly_criteria (X : Fin m → shell s r) (x : Fin s → ℝ) :
    x∈shellPoly X ↔ (∑i,x i)=0 ∧ (∀j, (∑i∈(X j).val,x i)≤0) ∧
      (∀i,-1≤x i ∧ x i≤1) := by
  constructor
  · rintro ⟨hz,hr⟩
    refine ⟨by simpa using hz,fun j=>by simpa [fullRows,rowBound] using hr (.inl j),?_⟩
    intro i
    have hp:=hr (.inr (i,true));have hn:=hr (.inr (i,false))
    simp [fullRows,rowBound,boxRow] at hn hp
    exact ⟨by linarith,hp⟩
  · rintro ⟨hz,hj,hb⟩; refine ⟨by simpa using hz,?_⟩
    rintro (j|⟨i,b⟩)
    · simpa [fullRows,rowBound] using hj j
    · cases b <;> simp [fullRows,rowBound,boxRow,hb]; linarith [(hb i).1]
theorem shellPoly_compact (X : Fin m → shell s r) : IsCompact (shellPoly X) := by
  let B : Set (Fin s→ℝ) := Set.Icc (fun _=>-1) (fun _=>1)
  have hb : IsCompact B:=isCompact_Icc
  have hc : IsClosed (shellPoly X) := by
    have eq : shellPoly X =
        {x | zeroRow s x=0} ∩ ⋂ j, {x | fullRows X j x≤rowBound j} := by
      ext x;simp [shellPoly,normalPoly]
    rw [eq]
    apply IsClosed.inter (isClosed_eq (zeroRow s).continuous_of_finiteDimensional continuous_const)
    exact isClosed_iInter fun j => isClosed_le (fullRows X j).continuous_of_finiteDimensional continuous_const
  apply hb.of_isClosed_subset hc
  intro x hx
  have hp := (shellPoly_criteria X x).mp hx
  exact ⟨fun i => (hp.2.2 i).1,fun i => (hp.2.2 i).2⟩

/-- Subtract the coefficient mean after strict separation of the true sample hull.
All samples have cardinality r, so this produces strict negative tests. -/
theorem hullFailure_strict {s r m : ℕ} (hs : 0<s) (hm : 0<m) (X : Fin m → shell s r)
    (hfail : (fun _ : Fin s => (r:ℝ)/s) ∉ shellHull X) :
    ∃ a : ShellNormal s, ∀j, (∑i∈(X j).val, a.val i)<0 := by
  classical
  have hf := Set.finite_range (fun j=>shellVector (X j).val)
  obtain ⟨f,b,hb,ho⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    (hf.isCompact_convexHull ℝ).isClosed hfail
  let u : Fin s → ℝ := fun i=>f (Pi.single i (1:ℝ))
  let avg:= (∑i,u i)/(s:ℝ)
  let a : Fin s → ℝ := fun i=>u i-avg
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have hz : ∑i,a i=0 := by
    simp only [a,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,avg];field_simp;ring
  have co : f (fun _ : Fin s => (r:ℝ)/s) = r*avg := by
    rw [dual_sum,←sum_mul];dsimp [avg,u];ring
  have test (j : Fin m) : f (shellVector (X j).val)= ∑i∈(X j).val,u i := by
    rw [dual_sum];simp [shellVector,u,Finset.sum_ite_mem]
  have neg (j : Fin m) : (∑i∈(X j).val,a i)<0 := by
    have hj := hb _ (subset_convexHull ℝ _ ⟨j,rfl⟩)
    rw [test] at hj; rw [co] at ho
    have hcard := (mem_powersetCard.mp (X j).property).2
    simp only [a,sum_sub_distrib,sum_const,nsmul_eq_mul,hcard];linarith
  have ne : ∃i,a i≠0 := by
    by_contra! ha
    simpa [ha] using neg ⟨0,hm⟩
  exact ⟨⟨a,hz,ne⟩,neg⟩
theorem hullFailure_active {s r m : ℕ} (hs : 0<s) (hm : 0<m) (X : Fin m → shell s r)
    (hfail : (fun _ : Fin s => (r:ℝ)/s) ∉ shellHull X) :
    ∃ (a : ShellNormal s) (q : Finset (RowIndex m s)), q.card=s-1 ∧
      a.val∈shellPoly X ∧ (∀j∈q,fullRows X j a.val=rowBound j) ∧
      ∀y,zeroRow s y=0 → (∀j∈q, fullRows X j y=rowBound j) → y=a.val := by
  classical
  obtain ⟨u,hu⟩:=hullFailure_strict hs hm X hfail
  let U:=u.val
  let c:ℝ:=1+∑i,|U i|
  have hpos : 0<c := by
    have := sum_nonneg (s:=Finset.univ) (f:=fun i=>|U i|) (fun i _=>abs_nonneg _)
    dsimp [c];linarith
  let v : Fin s → ℝ :=fun i=>U i/c
  have hv : v∈shellPoly X := by
    rw [shellPoly_criteria]
    refine ⟨?_,?_,?_⟩
    · simp [v,U,←sum_div,u.property.1]
    · intro j;dsimp only [v,U];rw [←sum_div];exact div_nonpos_of_nonpos_of_nonneg (hu j).le hpos.le
    · intro i; have hi:=single_le_sum (s:=Finset.univ) (f:=fun i=>|U i|) (fun _ _=>abs_nonneg _) (mem_univ i)
      have ha : |v i|≤1 := by
        rw [show v i=U i/c from rfl,abs_div,abs_of_pos hpos]
        apply (div_le_iff₀ hpos).mpr;dsimp [c];linarith
      exact abs_le.mp ha
  have hv0 : v≠0 := by
    obtain ⟨i,hi⟩:=u.property.2
    intro h;exact (div_ne_zero hi hpos.ne') (congrFun h i)
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have : Nonempty (RowIndex m s) := ⟨.inl ⟨0,hm⟩⟩
  obtain ⟨x,hx,hnx,hkernel⟩ := exists_separating_active_normal (zeroRow s) (fullRows X)
     rowBound (shellPoly_compact X) ⟨v,hv,hv0⟩
  have hz0 : zeroRow s≠0 := by
    intro h
    let i:Fin s:=⟨0,hs⟩
    have e:=LinearMap.congr_fun h (Pi.single i (1:ℝ))
    simp [Pi.single_apply] at e
  obtain ⟨q,hq,ha,hy⟩ := active_basis hz0 (fullRows X) rowBound hx hkernel
  have hn : ∃i,x i≠0 := by simpa using Function.ne_iff.mp hnx
  exact ⟨⟨x,by simpa using hx.1,hn⟩,q,hq,hx,ha,hy⟩
end StructureCompetition.Angular.WeightedCube
