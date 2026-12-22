module

public import MatrixCertificates.MultiplicationUpperDegrees
public import Mathlib.Algebra.Polynomial.Monic

@[expose] public section

namespace MultiplicationBudget.TaylorLower
open Polynomial
noncomputable section

private abbrev extend (W : Space ℝ) (b : ℝ[X]) := W ⊔ Submodule.span ℝ {b}
private abbrev Bounded (W : Space ℝ) (d : ℕ) := ∀ f ∈ W, f.natDegree ≤ d

private theorem split {W : Space ℝ} {b f : ℝ[X]} (h : f ∈ extend W b) :
    ∃ l ∈ W, ∃ a : ℝ, f = a • b + l := by
  obtain ⟨l, hl, u, hu, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  exact ⟨l, hl, a, add_comm ..⟩

private theorem boundExt {W : Space ℝ} {d : ℕ} {b : ℝ[X]}
    (hw : Bounded W d) (hb : b.natDegree ≤ d) : Bounded (extend W b) d := by
  intro f hf
  obtain ⟨l,hl,a,rfl⟩ := split hf
  exact (natDegree_add_le ..).trans (max_le ((natDegree_smul_le ..).trans hb) (hw l hl))

private theorem doubleGate {W : Space ℝ} {d : ℕ} (hw : Bounded W d) {f g : ℝ[X]}
    (hf : f ∈ W) (hg : g ∈ W) : Bounded (extend W (f*g)) (d+d) :=
  boundExt (fun y hy => (hw y hy).trans (by omega))
    (natDegree_mul_le.trans (add_le_add (hw f hf) (hw g hg)))

private theorem transfer {V W : Space ℝ} {p : ℝ[X]} {n : ℕ} (pr : Computes V n p)
    (h : V ≤ W) : Computes W n p := by
  induction pr generalizing W with
  | finish hp => exact .finish (h hp)
  | gate hf hg _ ih => exact .gate (h hf) (h hg) (ih (sup_le_sup_right h _))

private theorem makeOctic {p : ℝ[X]} {W : Space ℝ} (b4 : Bounded W 4)
    (pr : Computes W 3 p) (hd : p.natDegree=32) :
    ∃ U : Space ℝ, ∃ b : ℝ[X], Bounded U 4 ∧ b.Monic ∧ b.natDegree=8 ∧
      Computes (extend U b) 2 p := by
  cases pr with
  | @gate _ _ _ a b ha hb r =>
    let t := a*b
    have dt : t.natDegree ≤ 8 := natDegree_mul_le.trans (add_le_add (b4 _ ha) (b4 _ hb))
    have d8 : t.natDegree = 8 := by
      by_contra! bad
      have sw : Bounded W 7 := fun f hf => (b4 f hf).trans (by decide)
      have := Normal.remaining_bound r 7 (boundExt sw (by change t.natDegree ≤ 7; omega))
      omega
    have nz : t ≠ 0 := fun h => by simp [h] at d8
    have lc := leadingCoeff_ne_zero.mpr nz
    let u := C t.leadingCoeff⁻¹ * t
    have mon : u.Monic := by
      unfold u Monic
      simp [leadingCoeff_mul,lc]
    have du : u.natDegree = 8 := by simpa [u,natDegree_C_mul (inv_ne_zero lc)] using d8
    refine ⟨W,u,b4,mon,du,transfer r (sup_le le_sup_left (Submodule.span_le.mpr ?_))⟩
    rintro _ (rfl : _ = a*b)
    have hm : u ∈ extend W u := Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
    have h := (extend W u).smul_mem t.leadingCoeff hm
    change t ∈ extend W u
    have eq : t.leadingCoeff • u = t := by
      rw [smul_eq_C_mul,show u = C t.leadingCoeff⁻¹ * t from rfl,← mul_assoc,←map_mul,mul_inv_cancel₀ lc,map_one,one_mul]
    exact eq ▸ h

private theorem octic {p : ℝ[X]} (pr : Computes (inputs ℝ) 5 p) (hd : p.natDegree=32) :
    ∃ W : Space ℝ, ∃ b : ℝ[X], Bounded W 4 ∧ b.Monic ∧ b.natDegree=8 ∧
      Computes (extend W b) 2 p := by
  have start : Bounded (inputs ℝ) 1 := fun f hf => by
    simpa using Normal.compatible_start.span_degree_le (Normal.inputs_le hf)
  cases pr with
  | gate hf hg r =>
    have b2 := doubleGate start hf hg
    cases r with
    | gate hu hv r =>
      have b4 := doubleGate b2 hu hv
      exact makeOctic b4 r hd

private theorem nextGate {p b : ℝ[X]} {W : Space ℝ} {q d n : ℕ}
    (pr : Computes (extend W b) (n+1) p) (hw : Bounded W q) (db : b.natDegree=d)
    (small : q ≤ d) (full : 2^n*(q+d) < p.natDegree) :
    ∃ l ∈ W, ∃ r ∈ W, Computes (extend (extend W b) ((b+l)*(b+r))) n p := by
  cases pr with
  | @gate _ _ _ f g hf hg pr =>
    have h0 : Bounded (extend W b) d := boundExt (fun y hy => (hw y hy).trans small) db.le
    obtain ⟨l,hl,a,ef⟩ := split hf
    obtain ⟨r,hr,c,eg⟩ := split hg
    have big : q+d < (f*g).natDegree := by
      by_contra! bad
      exact (Nat.not_lt_of_ge (Normal.remaining_bound pr _ (boundExt
        (fun v hv => (h0 v hv).trans (by omega)) bad))) full
    have na : a ≠ 0 := by
      rintro rfl
      simp only [zero_smul,zero_add] at ef
      exact (Nat.not_lt_of_ge (natDegree_mul_le.trans (add_le_add (ef ▸ hw l hl) (h0 g hg)))) big
    have nc : c ≠ 0 := by
      rintro rfl
      simp only [zero_smul,zero_add] at eg
      have t := natDegree_mul_le (p:=f) (q:=g)
      have t' := h0 f hf
      have t'' := hw r hr
      rw [eg] at t big
      omega
    refine ⟨a⁻¹ • l,W.smul_mem _ hl,c⁻¹ • r,W.smul_mem _ hr,transfer pr ?_⟩
    refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ (rfl : _ = f*g)
    let t := (b+a⁻¹ • l)*(b+c⁻¹ • r)
    have ht : t ∈ extend (extend W b) t := Submodule.mem_sup_right (Submodule.mem_span_singleton_self t)
    have e : f*g = (a*c) • t := by
      have F : f = a • (b+a⁻¹ • l) := by simp [smul_add,smul_smul,na,ef]
      have G : g = c • (b+c⁻¹ • r) := by simp [smul_add,smul_smul,nc,eg]
      rw [F,G]
      simp only [t,smul_eq_C_mul,map_mul]
      ring
    rw [e]
    exact (extend (extend W b) t).smul_mem _ ht


private theorem perturb {b v : ℝ[X]} {d : ℕ} (hm : b.Monic) (hd : b.natDegree = d)
    (hv : v.natDegree < d) : (b+v).Monic ∧ (b+v).natDegree=d := by
  have h : v.natDegree < b.natDegree := hd ▸ hv
  exact ⟨hm.add_of_left (degree_lt_degree h),(natDegree_add_eq_left_of_natDegree_lt h).trans hd⟩

private theorem doubleTop {b l r : ℝ[X]} {d : ℕ} (hm : b.Monic) (hd : b.natDegree=d)
    (pos : 1 < d) (hl : l.natDegree < d-1) (hr : r.natDegree < d-1) :
    ((b+l)*(b+r)).Monic ∧ ((b+l)*(b+r)).natDegree = d+d ∧
    ((b+l)*(b+r)).coeff (d+d-1) = 2*b.coeff (d-1) := by
  obtain ⟨ml,dl⟩ := perturb hm hd (by omega : l.natDegree < d)
  obtain ⟨mr,dr⟩ := perturb hm hd (by omega : r.natDegree < d)
  have dd := natDegree_mul ml.ne_zero mr.ne_zero
  rw [dl,dr] at dd
  have h := ml.nextCoeff_mul mr
  rw [nextCoeff_of_natDegree_pos (by omega),nextCoeff_of_natDegree_pos (by omega),
    nextCoeff_of_natDegree_pos (by omega),dd,dl,dr,coeff_add,coeff_add,
    coeff_eq_zero_of_natDegree_lt hl,coeff_eq_zero_of_natDegree_lt hr] at h
  exact ⟨ml.mul mr,dd,by linarith⟩

private theorem readout {W : Space ℝ} {g p : ℝ[X]} {d : ℕ} (hp : p ∈ extend W g)
    (hm : p.Monic) (hd : p.natDegree=d) (mg : g.Monic) (dg : g.natDegree=d)
    (hw : ∀ v ∈ W, v.natDegree < d) : ∃ z ∈ W, p = g+z := by
  obtain ⟨z,hz,a,e⟩ := split hp
  have h := congrArg (fun f : ℝ[X] => f.coeff d) e
  change p.coeff d = (a • g+z).coeff d at h
  rw [coeff_add,AddMonoidAlgebra.coeff_smul_apply,coeff_eq_zero_of_natDegree_lt (hw z hz),
    ←hd,coeff_natDegree,hm,hd,←dg,coeff_natDegree,mg] at h
  have ha : a=1 := by simpa using h.symm
  exact ⟨z,hz,by simpa [ha] using e⟩

private theorem square15 {h : ℝ[X]} (hb : h.natDegree ≤ 8) (hc : h.coeff 7 = 0) :
    (h^2).coeff 15 = 0 := by
  rw [pow_two,coeff_mul]
  apply Finset.sum_eq_zero
  intro ij hij
  have sum := Finset.mem_antidiagonal.mp hij
  rcases ij with ⟨i,j⟩
  change i+j=15 at sum
  change h.coeff i * h.coeff j = 0
  by_cases hi : 8 < i
  · rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt hi),zero_mul]
  by_cases hj : 8 < j
  · rw [coeff_eq_zero_of_natDegree_lt (hb.trans_lt hj),mul_zero]
  rcases (show i=7 ∨ j=7 by omega) with rfl|rfl <;> simp [hc]

private theorem patch {p m : ℝ[X]} (hm : m.Monic) (hd : m.natDegree=16) (mc : m.coeff 15=0)
    (hb : (p-m^2).natDegree ≤ 16) (hc : (p-m^2).coeff 15=0) :
    ∃ s : ℝ[X], s.Monic ∧ s.natDegree=16 ∧ s.coeff 15=0 ∧ (p-s^2).natDegree ≤ 14 := by
  let k := (p-m^2).coeff 16/2
  let s := m + C k
  obtain ⟨ms,ds⟩ := perturb hm hd (show (C k).natDegree < 16 by simp)
  refine ⟨s,ms,ds,by simp [s,mc],?_⟩
  have em : p-s^2 = (p-m^2) - C (2*k)*m - C (k*k) := by
    simp only [s,map_mul,map_ofNat]
    ring
  rw [em,natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_C]
  rw [ite_eq_right (by omega)]
  by_cases h15 : j=15
  · subst j; simp only [hc,mc,mul_zero,sub_zero]
  by_cases h16 : j=16
  · subst j
    have m16 : m.coeff 16 = 1 := by rw [←hd,coeff_natDegree,hm]
    simp [k,m16]
    ring
  rw [coeff_eq_zero_of_natDegree_lt (p:=p-m^2) (by omega),
    coeff_eq_zero_of_natDegree_lt (p:=m) (by omega)]
  ring


theorem five_centered_square {p : ℝ[X]} (prog : Computes (inputs ℝ) 5 p)
    (hm : p.Monic) (hd : p.natDegree=32) (hc : p.coeff 31=0) :
    ∃ s : ℝ[X], s.Monic ∧ s.natDegree=16 ∧ s.coeff 15=0 ∧ (p-s^2).natDegree ≤ 14 := by
  obtain ⟨W,b,b4,mb,db,pr⟩ := octic prog hd
  have b8 : Bounded (extend W b) 8 := boundExt (fun v hv => (b4 v hv).trans (by decide)) db.le
  obtain ⟨l,hl,r,hr,pr⟩ := nextGate pr b4 db (by decide) (by rw [hd]; decide)
  let g := (b+l)*(b+r)
  have dl := b4 _ hl
  have dr := b4 _ hr
  obtain ⟨mg,dg',cg'⟩ := doubleTop mb db (by decide) (by omega : l.natDegree<8-1)
    (by omega : r.natDegree<8-1)
  have dg : g.natDegree = 16 := dg'
  have cg : g.coeff 15 = 2*b.coeff 7 := cg'
  obtain ⟨u,hu,v,hv,pr⟩ := nextGate pr b8 dg (by decide) (by rw [hd]; decide)
  let f := (g+u)*(g+v)
  have du := b8 _ hu
  have dv := b8 _ hv
  obtain ⟨mf,df',cf'⟩ := doubleTop mg dg (by decide) (by omega : u.natDegree<16-1)
    (by omega : v.natDegree<16-1)
  have cf : f.coeff 31 = 2*g.coeff 15 := cf'
  have df : f.natDegree = 32 := df'
  have b16 : Bounded (extend (extend W b) g) 16 :=
    boundExt (fun y hy => (b8 y hy).trans (by decide)) dg.le
  have hp : p ∈ extend (extend (extend W b) g) f := by cases pr with | finish hp => exact hp
  obtain ⟨z,hz,ep⟩ := readout hp hm hd mf df (fun y hy => (b16 y hy).trans_lt (by decide))
  have dz := b16 z hz
  have z31 : z.coeff 31=0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have g15 : g.coeff 15=0 := by rw [ep,coeff_add,z31,cf] at hc; linarith
  have b7 : b.coeff 7=0 := by linarith
  have strip7 (y : ℝ[X]) (hy : y ∈ extend W b) : y.coeff 7=0 := by
    obtain ⟨w,hw,c,rfl⟩ := split hy
    have dw := b4 w hw
    simp [b7,coeff_eq_zero_of_natDegree_lt (by omega : w.natDegree<7)]
  have z15 : z.coeff 15=0 := by
    obtain ⟨w,hw,c,e⟩ := split hz
    have dw := b8 w hw
    simp [e,g15,coeff_eq_zero_of_natDegree_lt (by omega : w.natDegree<15)]
  let a := (1/2 : ℝ) • (u+v)
  let h := (1/2 : ℝ) • (u-v)
  have a8 : a ∈ extend W b := (extend W b).smul_mem _ ((extend W b).add_mem hu hv)
  have h8 : h ∈ extend W b := (extend W b).smul_mem _ ((extend W b).sub_mem hu hv)
  have da := b8 a a8
  have dh := b8 h h8
  let m := g+a
  obtain ⟨mm,dm⟩ := perturb mg dg (by omega : a.natDegree<16)
  have m15 : m.coeff 15=0 := by simp [m,g15,coeff_eq_zero_of_natDegree_lt (by omega : a.natDegree<15)]
  have err : p-m^2 = z-h^2 := by
    rw [ep]
    dsimp only [m,a,h,f]
    simp only [smul_eq_C_mul]
    have two : C (1/2 : ℝ) + C (1/2 : ℝ) = 1 := by rw [←map_add]; norm_num
    linear_combination (norm := ring) -(g*(u+v) + (2*C (1/2 : ℝ)+1)*u*v)*two
  apply patch mm dm m15
  · rw [err]
    exact (natDegree_sub_le ..).trans (max_le dz ((natDegree_pow_le ..).trans (by omega)))
  · rw [err,coeff_sub,z15,square15 dh (strip7 h h8),sub_zero]

end
end MultiplicationBudget.TaylorLower
#print axioms MultiplicationBudget.TaylorLower.five_centered_square
