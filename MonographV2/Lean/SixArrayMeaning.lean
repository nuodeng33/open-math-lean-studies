import SixProductMeaning
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

def meaningVec {g:Array GraphOp} {n:ℕ} (A:Array (Matched g)) (x:ℕ→ℝ):Fin n→ℝ:=
  fun i=>A[i.val]!.meaning x

theorem matched_array_ofFn {g:Array GraphOp} {n:ℕ} (A:Array (Matched g)) (h:A.size=n):
    Array.ofFn (fun i:Fin n=>A[i.val]!)=A:=by
  apply Array.ext
  · simpa only [Array.size_ofFn] using h.symm
  · intro i h1 h2
    rw [Array.getElem_ofFn]
    exact getElem!_pos A i h2

theorem meaningVec_set {g:Array GraphOp} {n:ℕ} (A:Array (Matched g)) (h:A.size=n)
    (j:Fin n) (r:Matched g) (x:ℕ→ℝ):
    meaningVec (A.set! j.val r) x=Function.update (meaningVec A x) j (r.meaning x):=by
  funext i
  by_cases hi:i=j
  · subst i
    simp only [meaningVec,Function.update_self]
    rw [Array.getElem!_set!_self A j.val r (by rw [h]; exact j.isLt)]
  · have hj:j.val≠i.val:=fun hh=>hi (Fin.ext hh.symm)
    simp only [meaningVec,Function.update_of_ne hi]
    rw [Array.getElem!_set!_ne A j.val i.val r hj]

theorem meaningVec_addScaled {g:Array GraphOp} {n m:ℕ} (A B:Array (Matched g))
    (ha:A.size=n) (hb:B.size=m) (hm:m≤n) (t:Matched g) (x:ℕ→ℝ):
    (addScaled6 A B t).size=n ∧
    meaningVec (addScaled6 A B t) x=meaningVec A x+(t.meaning x)•padSlots (m:=n) (meaningVec (n:=m) B x) := by
  unfold addScaled6
  have hfold:∀ (l:List ℕ),l.Nodup→(∀ k∈l,k<m)→∀ (C:Array (Matched g)),C.size=n→
      (l.foldl (fun a i=>a.set! i (a[i]!+B[i]!*t)) C).size=n ∧
      ∀ k:Fin n,(l.foldl (fun a i=>a.set! i (a[i]!+B[i]!*t)) C)[k.val]!.meaning x
        =C[k.val]!.meaning x+(if k.val∈l then B[k.val]!.meaning x*t.meaning x else 0) := by
    intro l
    induction l with
    | nil=>intro _ _ C hc; simp [hc]
    | cons j l ih=>
      intro hn hmem C hc
      let D:=C.set! j (C[j]!+B[j]!*t)
      have hj:j<n:=(hmem j (by simp)).trans_le hm
      have hd:D.size=n:=by simp [D,hc]
      obtain ⟨hs,he⟩:=ih (List.nodup_cons.mp hn).2 (fun k hk=>hmem k (by simp [hk])) D hd
      refine ⟨hs,?_⟩
      intro k
      rw [List.foldl_cons]
      rw [he]
      by_cases hk:k.val=j
      · have hj':j<C.size:=by rwa [hc]
        have hnmem:¬j∈l:=(List.nodup_cons.mp hn).1
        rw [hk]
        dsimp only [D]
        rw [Array.getElem!_set!_self C j _ hj']
        simp [hnmem]
      · have hne:j≠k.val:=Ne.symm hk
        dsimp only [D]
        rw [Array.getElem!_set!_ne C j k.val _ hne]
        simp [hk]
  obtain ⟨hs,he⟩:=hfold (List.range B.size) (List.nodup_range) (fun k hk=>by simpa [hb] using List.mem_range.mp hk) A ha
  refine ⟨hs,?_⟩
  funext k
  unfold meaningVec
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [he k]
  by_cases hk:k.val<m
  · simp [padSlots,hk,hb,mul_comm]
  · simp [padSlots,hk,hb]

def matchedQuotStage {g:Array GraphOp} (tau kap:Matched g) (Y G:Array (Matched g)) (p:ℕ):Array (Matched g):=
  (List.range p).foldl (fun F k=>
    let i:=32-k
    F.set! (i-12) (Y[i]!-product6 tau kap F G i)) (Array.replicate 21 0)

/-- Exact original array-fold quotient equals the symbolic quotient
whose invariant was proven independently. -/
theorem matchedQuotStage_meaning {g:Array GraphOp} (tau kap:Matched g) (Y G:Array (Matched g)) (x:ℕ→ℝ)
    (_hy:Y.size=33) (hg:G.size=13) (p:ℕ) (hp:p≤20):
    (matchedQuotStage tau kap Y G p).size=21 ∧
    meaningVec (matchedQuotStage tau kap Y G p) x=
      sixQuotStage (tau.meaning x) (kap.meaning x) (meaningVec Y x) (meaningVec G x) p := by
  induction p with
  | zero =>
    refine ⟨by simp [matchedQuotStage],?_⟩
    funext i
    simp [matchedQuotStage,meaningVec,sixQuotStage,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,i.isLt]
  | succ p ih=>
    have hp':p<20:=by omega
    obtain ⟨hs,he⟩:=ih (by omega)
    let A:=matchedQuotStage tau kap Y G p
    let j:Fin 21:=⟨20-p,by omega⟩
    let k:Fin 33:=⟨32-p,by omega⟩
    have hj:32-p-12=j.val:=by dsimp [j]; omega
    have hr:matchedQuotStage tau kap Y G (p+1)=A.set! j.val (Y[k.val]!-product6 tau kap A G k.val):=by
      simp [matchedQuotStage,List.range_succ,List.foldl_append,A,j,k,hj]
    rw [hr]
    refine ⟨by simp [hs,A],?_⟩
    rw [meaningVec_set A (by exact hs) j _ x]
    have hprod:(product6 tau kap A G k.val).meaning x=
      slotConvolution (tau.meaning x) (kap.meaning x) (meaningVec (n:=21) A x) (meaningVec (n:=13) G x) ⟨k.val,by omega⟩:=by
      nth_rw 1 [←matched_array_ofFn A (by exact hs)]
      nth_rw 1 [←matched_array_ofFn G hg]
      exact product6_meaning_21_13 tau kap _ _ ⟨k.val,by omega⟩ x
    rw [Matched.meaning_sub,hprod]
    change Function.update (meaningVec A x) j (meaningVec Y x k-
      slotConvolution (tau.meaning x) (kap.meaning x) (meaningVec (n:=21) A x) (meaningVec (n:=13) G x) ⟨k.val,by omega⟩)=_
    rw [show meaningVec A x=sixQuotStage (tau.meaning x) (kap.meaning x) (meaningVec Y x) (meaningVec G x) p from he]
    simp [sixQuotStage,hp',j,k]

#print axioms matchedQuotStage_meaning
#print axioms meaningVec_addScaled
end
end ChapterSixVolume
