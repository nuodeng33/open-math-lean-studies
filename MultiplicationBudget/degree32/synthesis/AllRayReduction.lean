import MatrixCertificates.MultiplicationFivefold
import MatrixCertificates.MultiplicationScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The finite-anchor reduction for every ordinary real ray at X^32.
The signed binomial anchor neighborhoods are the separate interval inputs. -/
namespace MF25.AllRay
open Filter Topology Polynomial MultiplicationBudget
noncomputable section

abbrev Idx := Fin 32
abbrev Vec := Idx → ℝ
def w (i : Idx) := 32-i.val
def eff (i : Idx) : Prop := i.val=3 ∨ (5 : ℕ) ≤ i.val
instance (i : Idx) : Decidable (eff i) := by unfold eff; infer_instance
def ord (q : ℕ → ℝ) (i : Idx) : ℕ := if i.val=3 ∧ q 3=0 then 2 else 1
def lc (q : ℕ → ℝ) (s : ℝ) := 1+s*q 32
def head (q : ℕ → ℝ) (i : Idx) (s : ℝ) : ℝ :=
  if i.val=3 then
    if q 3=0 then -(q 4*q 31)/(8*(lc q s)^2)
    else q 3/lc q s-s*(q 4*q 31)/(8*(lc q s)^2)
  else if (5 : ℕ) ≤ i.val then q i.val/lc q s else 0
def red (q : ℕ → ℝ) (s : ℝ) (i : Idx) := s^(ord q i)*head q i s

theorem reduced_coeff (q : ℕ → ℝ) (s : ℝ) (i : Idx) :
    red q s i = if i.val=3 then
      s*q 3/lc q s-(s*q 4/lc q s)*(s*q 31/lc q s)/8
    else if (5 : ℕ) ≤ i.val then s*q i.val/lc q s else 0 := by
  unfold red ord head
  by_cases h : i.val=3 <;> by_cases e : q 3=0 <;> simp [h,e,div_eq_mul_inv] <;>
    (try split_ifs) <;> (try simp only [← inv_pow]) <;> ring

private theorem head_cont (q : ℕ → ℝ) (i : Idx) : ContinuousAt (head q i) 0 := by
  unfold head
  by_cases hi : i.val = 3 <;> by_cases hq : q 3 = 0 <;> by_cases hh : (5 : ℕ) ≤ i.val <;>
    (try simp [hi,hq,hh,lc]) <;> fun_prop (disch := norm_num [lc])

private theorem inactive (q : ℕ → ℝ) (i : Idx) (h : head q i 0 = 0) :
    ∀ s, head q i s=0 := by
  intro s
  unfold head lc at *
  split_ifs at h ⊢ <;> simp_all

private theorem active_eff {q : ℕ → ℝ} {i : Idx} (h : head q i 0 ≠ 0) : eff i := by
  by_contra hn
  simp only [eff,not_or] at hn
  exact h (by simp [head,hn.1,hn.2])

private theorem weight_pos (i : Idx) : 0 < w i := by
  have hi:=i.isLt
  unfold w
  omega

theorem no_weight_tie (q : ℕ → ℝ) {i j : Idx} (hne : i≠j) :
    ord q i * w j ≠ ord q j * w i := by
  have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
  have hi:=i.isLt
  have hj:=j.isLt
  unfold ord w
  split_ifs <;> simp_all <;> omega

private theorem small_root {n : ℕ} (hn : n≠0) {s d : ℝ}
    (hd : 0<d) (hs : 0<s) (hlt : s<d^n) :
    ∃ u : ℝ, (0<u ∧ u<d) ∧ u^n=s := by
  have h := intermediate_value_Ioo (a:=(0:ℝ)) (b:=d) (f:=fun t : ℝ => t^n)
    hd.le (continuous_id.pow n).continuousOn
  exact h (show s ∈ Set.Ioo ((0:ℝ)^n) (d^n) by simpa [hn] using And.intro hs hlt)

/-- At every small nonzero parameter the free-readout quotient either vanishes
or a real dilation lies in an epsilon cube at one of the finite signed anchors. -/
theorem isolate (q : ℕ → ℝ) (ε : ℝ) (hε : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ ∀ s : ℝ, s≠0 → |s|<δ →
      (∀ i, red q s i=0) ∨
      ∃ (k : Idx) (sign r : ℝ), eff k ∧ (sign=1 ∨ sign= -1) ∧ 0<r ∧
        ∀ i, |red q s i/r^(w i)-(if i=k then sign else 0)|<ε := by
  classical
  let A := Finset.univ.filter (fun i : Idx => head q i 0 ≠ 0)
  by_cases hA : A.Nonempty
  · obtain ⟨k,hk,hmin⟩ := A.exists_min_image (fun i => (ord q i : ℚ)/(w i)) hA
    have mem (i : Idx) : i∈A ↔ head q i 0 ≠ 0 := by simp [A]
    have hle (i : Idx) (hi : i∈A) : ord q k*w i ≤ ord q i*w k := by
      have hp (j : Idx) : (0:ℚ)<w j := by exact_mod_cast weight_pos j
      exact_mod_cast (div_le_div_iff₀ (hp k) (hp i)).mp (hmin i hi)
    have hh := (mem k).mp hk
    have wk := weight_pos k
    let c : ℝ := |head q k 0| ^ (w k : ℝ)⁻¹
    have hc : 0<c := Real.rpow_pos_of_pos (abs_pos.mpr hh) _
    have heq : c^(w k)=|head q k 0| := by
      dsimp only [c]
      rw [← Real.rpow_natCast,← Real.rpow_mul (abs_nonneg _)]
      simp [Nat.ne_of_gt wk]
    have side (b : ℝ) (hb : b=1 ∨ b= -1) :
        ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, 0<t → t<δ →
          ∃ (sg r : ℝ), (sg=1 ∨ sg= -1) ∧ 0<r ∧
            ∀ i, |red q (b*t) i/r^(w i)-(if i=k then sg else 0)|<ε := by
      let ex (i : Idx) := ord q i*w k-ord q k*w i
      let f (i : Idx) (u : ℝ) := b^(ord q i)*head q i (b*u^(w k))*u^(ex i)/c^(w i)
      have cont (i : Idx) : ContinuousAt (f i) 0 := by
        have arg : ContinuousAt (fun u : ℝ => b*u^(w k)) 0 := by fun_prop
        have hh' : ContinuousAt (head q i) (b*0^(w k)) := by simpa [wk.ne'] using head_cont q i
        have cv : ContinuousAt (fun u : ℝ => head q i (b*u^(w k))) 0 := hh'.comp (f := fun u : ℝ => b*u^(w k)) arg
        exact (((continuousAt_const.mul cv).mul
          (continuousAt_id.pow _)).div_const _)
      let sg := b^(ord q k)*head q k 0/(c^(w k))
      have sgabs : |sg|=1 := by
        dsimp only [sg]; rw [heq,abs_div,abs_mul,abs_pow,abs_abs]
        have ab : |b|=1 := by rcases hb with rfl|rfl <;> norm_num
        simp [ab,hh]
      have hs : sg=1 ∨ sg= -1 := abs_eq (by norm_num) |>.mp sgabs
      have at0 (i : Idx) : f i 0 = if i=k then sg else 0 := by
        by_cases ik : i=k
        · subst i; simp [f,sg,ex,wk.ne']
        · by_cases hi : i∈A
          · have hn : ex i≠0 := by
              dsimp only [ex]; have hx:=hle i hi
              have hne:=no_weight_tie q ik
              omega
            simp [f,ik,hn]
          · have hz : head q i 0=0 := by simpa [mem] using hi
            simp [f,ik,wk.ne',hz]
      have ev : ∀ᶠ u in nhds (0:ℝ), ∀ i : Idx, |f i u-f i 0|<ε := by
        apply Filter.eventually_all.mpr
        intro i
        simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (cont i) ε hε)
      obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp ev
      refine ⟨d^(w k),pow_pos hd _,?_⟩
      intro t ht htd
      obtain ⟨u,⟨hu,hud⟩,he⟩:=small_root wk.ne' hd ht htd
      subst t
      refine ⟨sg,c*u^(ord q k),hs,mul_pos hc (pow_pos hu _),?_⟩
      intro i
      have bound:=hball (show u∈Metric.ball 0 d by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hu] using hud) i
      rw [at0] at bound
      convert bound using 2
      by_cases hi : i∈A
      · have E : ex i+ord q k*w i=ord q i*w k := Nat.sub_add_cancel (hle i hi)
        dsimp only [red,f]
        rw [mul_pow,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm (w k) (ord q i),←E,pow_add]
        field_simp
      · have hz := inactive q i (by simpa [mem] using hi)
        simp [red,f,hz]
    obtain ⟨a,ha,hpos⟩ := side 1 (Or.inl rfl)
    obtain ⟨b,hb,hneg⟩ := side (-1) (Or.inr rfl)
    refine ⟨min a b,lt_min ha hb,?_⟩
    intro s hs hsmall
    right
    refine ⟨k,?_⟩
    rcases lt_or_gt_of_ne hs with hn|hp
    · obtain ⟨sg,r,hsg,hr,h⟩:=hneg (-s) (neg_pos.mpr hn) (by simpa [abs_of_neg hn] using hsmall.trans_le (min_le_right a b))
      exact ⟨sg,r,active_eff hh,hsg,hr,by simpa using h⟩
    · obtain ⟨sg,r,hsg,hr,h⟩:=hpos s hp (by simpa [abs_of_pos hp] using hsmall.trans_le (min_le_left a b))
      exact ⟨sg,r,active_eff hh,hsg,hr,by simpa using h⟩
  · refine ⟨1,by norm_num,?_⟩
    intro s _ _; left; intro i
    have hz : head q i 0=0 := by
      by_contra hn
      exact hA ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hn⟩⟩
    simp [red,inactive q i hz]

def low₂ (p : ℝ[X]) : ℝ[X] := C (p.coeff 0)+C (p.coeff 1)*X+C (p.coeff 2)*X^2
def quart (p : ℝ[X]) : ℝ[X] := C (p.coeff 4)*(X+C (p.coeff 31/32))^4
def cut (p : ℝ[X]) : ℝ[X] := p-quart p-low₂ (p-quart p)
def raw (p : ℝ[X]) : Prop :=
  ∃ z : Fin 35 → ℝ, Rank32.wire .product20 (fun j => C (z j)) X=p

private theorem lowdeg (p : ℝ[X]) : (low₂ p).natDegree≤2 := by
  unfold low₂; compute_degree!
private theorem qdeg (p : ℝ[X]) : (quart p).natDegree≤4 := by
  unfold quart; compute_degree!

private theorem cutdeg (p : ℝ[X]) (dp : p.natDegree≤32) :
    (cut p).natDegree≤32 :=
  (natDegree_sub_le ..).trans (max_le ((natDegree_sub_le ..).trans
    (max_le dp ((qdeg _).trans (by decide)))) ((lowdeg _).trans (by decide)))

private theorem cf_cut (p : ℝ[X]) (j : ℕ) :
    (cut p).coeff j = if j=3 then p.coeff 3-p.coeff 4*p.coeff 31/8
                      else if (5:ℕ) ≤ j then p.coeff j else 0 := by
  by_cases h : (5:ℕ) ≤ j
  · simp [cut,h,show j≠3 by omega,coeff_eq_zero_of_natDegree_lt
      (show (low₂ (p-quart p)).natDegree<j from by have := lowdeg (p-quart p);omega),
      coeff_eq_zero_of_natDegree_lt (show (quart p).natDegree<j from by have := qdeg p;omega)]
  · have hj : j≤4 := by omega
    by_cases lo : j<3
    · have id (v : ℝ[X]) : (low₂ v).coeff j=v.coeff j := by
        unfold low₂
        interval_cases j <;> simp only [coeff_add,coeff_C_mul,coeff_C,coeff_X,coeff_X_pow] <;> norm_num
      rw [cut,coeff_sub,id,sub_self]
      simp [h,show j≠3 by omega]
    · have lz : (low₂ (p-quart p)).coeff j=0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have := lowdeg (p-quart p); omega
      rw [cut, coeff_sub, lz, sub_zero, coeff_sub]
      rcases (show j=3 ∨ j=4 by omega) with rfl|rfl <;>
        (simp only [quart,coeff_C_mul,coeff_X_add_C_pow]; norm_num <;> ring)

private theorem raw_monomial : raw (X^32) := by
  refine ⟨fun j => if j.val=34 then 1 else 0,?_⟩
  norm_num [Rank32.wire];ring

private theorem restore (p : ℝ[X]) (top : p.coeff 32=1) (h : raw (cut p)) :
    Computes (inputs ℝ) 6 p := by
  obtain ⟨z,hz⟩:=h
  have ht : (cut p).coeff 32=1 := by simpa [cf_cut] using top
  have hn : (Rank32.wire .product20 (fun j=>C (z j)) X).coeff 32≠0 := by rw [hz,ht];norm_num
  obtain ⟨z',h'⟩ := Fivefold.add_centroid_quartic .product20 z (p.coeff 4)
    (low₂ (p-quart p)) (lowdeg _) hn
  rw [hz] at h'
  have ho : Fivefold.offset (Fivefold.coeffs (cut p))=p.coeff 31/32 := by
    simp [Fivefold.offset,Fivefold.coeffs,cf_cut,top]
  rw [ho] at h'
  have eq : Rank32.wire .product20 (fun j=>C (z' j)) X=p := by
    rw [h'];change cut p+quart p+low₂ (p-quart p)=p
    unfold cut;abel
  rw [←eq]; exact Rank32.wire_computes ..

/-- These are just the finitely many coefficient cubes, in the monic chart.
No assumption about a ray, its limits, or an omitted target is needed. -/
def Anchors (ε : ℝ) : Prop := ∀ (k : Idx) (sg : ℝ), eff k → (sg=1 ∨ sg= -1) →
    ∀ p : ℝ[X], p.natDegree≤32 → p.coeff 32=1 →
      (∀ i : Idx, |p.coeff i.val-(if i=k then sg else 0)|<ε) → raw p

private theorem scaled_ray (q : ℝ[X]) (s r : ℝ) (hr : r≠0)
    (hn : lc q.coeff s≠0) (hq : q.natDegree≤32) :
    let p : ℝ[X] := X^32+C s*q
    let y : ℝ[X] := (lc q.coeff s*r^32)⁻¹ • p.comp (C r*X)
    y.natDegree≤32 ∧ y.coeff 32=1 ∧
    (∀ i : Idx, (cut y).coeff i.val=red q.coeff s i/r^(w i)) ∧
    (Computes (inputs ℝ) 6 y → Computes (inputs ℝ) 6 p) := by
  dsimp only
  let p : ℝ[X] := X^32+C s*q
  let a := lc q.coeff s*r^32
  let y : ℝ[X] := a⁻¹ • p.comp (C r*X)
  change y.natDegree≤32 ∧ y.coeff 32=1 ∧ _ ∧ _
  have dp : p.natDegree≤32 := (natDegree_add_le ..).trans
    (max_le (by simp) ((natDegree_C_mul_le ..).trans hq))
  have cf (i : ℕ) : y.coeff i = a⁻¹*(p.coeff i*r^i) := by
    simp [y,coeff_smul]
  have dy : y.natDegree≤32 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr;intro i hi
    rw [cf,coeff_eq_zero_of_natDegree_lt (dp.trans_lt hi)];ring
  have ht : y.coeff 32=1 := by
    rw [cf]; simp [p,a,lc,coeff_X_pow] at *;field_simp
  have cl (i : ℕ) (hi : i<32) :
      y.coeff i=(s*q.coeff i/lc q.coeff s)/r^(32-i) := by
    rw [cf];simp only [p,coeff_add,coeff_X_pow,if_neg (by omega : i≠32),zero_add,coeff_C_mul,a]
    have ex : r^(32-i)*r^i=r^32 := by rw [←pow_add,Nat.sub_add_cancel hi.le]
    field_simp;linear_combination s*q.coeff i*ex
  refine ⟨dy,ht,?_,?_⟩
  · intro i
    rw [cf_cut,reduced_coeff]
    by_cases h3 : i.val=3
    · simp only [h3,if_true,w]
      rw [cl 3 (by decide),cl 4 (by decide),cl 31 (by decide)]
      norm_num
      field_simp
    · simp only [h3,if_false];split_ifs
      · exact cl i.val i.isLt
      · simp
  · intro have_y
    have prog := (have_y.rescaleInput r⁻¹).scaleOutput a
    have an : a≠0 := mul_ne_zero hn (pow_ne_zero _ hr)
    convert prog using 1
    ext j
    simp only [coeff_smul,smul_eq_mul,comp_C_mul_X_coeff,inv_pow]
    field_simp
    dsimp [a]
    ring

/-- Finite-anchor conditional theorem for the *original* six-product model. -/
theorem all_rays (ε : ℝ) (hε : 0<ε) (anchors : Anchors ε)
    (q : ℝ[X]) (hq : q.natDegree≤32) :
    ∃ δ : ℝ, 0<δ ∧ ∀ s : ℝ, s≠0 → |s|<δ →
      Computes (inputs ℝ) 6 (X^32+C s*q) := by
  obtain ⟨d,hd,H⟩:=isolate q.coeff ε hε
  have nonzero : ∀ᶠ s : ℝ in nhds 0, lc q.coeff s≠0 := by
    have hc : ContinuousAt (lc q.coeff) 0 := by unfold lc;fun_prop
    exact hc.eventually_ne (by simp [lc])
  obtain ⟨d',hd',hb⟩:=Metric.mem_nhds_iff.mp nonzero
  refine ⟨min d d',lt_min hd hd',?_⟩
  intro s hs small
  have hn:=hb (show s∈Metric.ball 0 d' by
    simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using small.trans_le (min_le_right d d'))
  rcases H s hs (small.trans_le (min_le_left ..)) with allzero|⟨k,sg,r,hk,hsg,hr,isl⟩
  · obtain ⟨dy,hy,ce,back⟩:=scaled_ray q s 1 (by norm_num) hn hq
    apply back;apply restore _ hy
    let y := (lc q.coeff s*1^32)⁻¹ • (X^32+C s*q).comp (C 1*X)
    change raw (cut y)
    have he : cut y=X^32 := by
      ext j
      by_cases hj : j<32
      · simpa [y,allzero,coeff_X_pow,show j≠32 by omega] using ce ⟨j,hj⟩
      · by_cases eq : j=32
        · subst j;simpa [cf_cut,y,coeff_X_pow] using hy
        · have hlt : 32<j := by omega
          have dc := cutdeg y dy
          simp [coeff_eq_zero_of_natDegree_lt (dc.trans_lt hlt),coeff_X_pow,eq]
    rw [he];exact raw_monomial
  · obtain ⟨dy,hy,ce,back⟩:=scaled_ray q s r hr.ne' hn hq
    apply back;apply restore _ hy
    apply anchors k sg hk hsg _ (cutdeg _ dy)
    · simpa only [cf_cut,show (32:ℕ)≠3 by decide,if_false,show (5:ℕ)≤32 by decide,if_true] using hy
    · intro i;rw [ce];exact isl i

#print axioms no_weight_tie
#print axioms isolate
#print axioms all_rays
end
end MF25.AllRay
