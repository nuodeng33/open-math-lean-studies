module

public import Spectra.Extension
public import MatrixCertificates.RationalHighObstruction
public import Mathlib.Algebra.MvPolynomial.Basic

/-! Universal `m`-gate straight-line scalar program template over `ℚ` and `ℝ`,
retaining every coefficient row through `2^m`, permitting free readouts, redundant
gates, and arbitrary intermediate degree overshoot (`TYPICAL-COST.md` §1, pp. 117–118). -/
@[expose] public section

namespace Ch6Upper.TypicalCost

open Polynomial MultiplicationBudget MultiplicationBudget.Spectra
noncomputable section

def tmplWidth : ℕ → ℕ → ℕ
  | 0, L => L
  | n + 1, L => L + (L + tmplWidth n (L + 1))

abbrev width (m : ℕ) : ℕ := tmplWidth m 2

abbrev Weights (m : ℕ) := Fin (width m) → ℝ
abbrev Vec (r : ℕ) := Fin (r + 1) → ℝ

def linComb {R : Type*} [CommRing R] {L : ℕ} (bs : Fin L → R[X]) (w : Fin L → R) : R[X] :=
  ∑ i : Fin L, C (w i) * bs i

def splitLeft {α : Type*} {a b : ℕ} (z : Fin (a + b) → α) : Fin a → α :=
  fun i => z (Fin.castAdd b i)

def splitRight {α : Type*} {a b : ℕ} (z : Fin (a + b) → α) : Fin b → α :=
  fun j => z (Fin.natAdd a j)

def joinFin {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) : Fin (a + b) → α :=
  Fin.append u v

@[simp] theorem splitLeft_joinFin {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) :
    splitLeft (joinFin u v) = u := by
  funext i
  simp [splitLeft, joinFin, Fin.append, Fin.addCases]

@[simp] theorem splitRight_joinFin {α : Type*} {a b : ℕ} (u : Fin a → α) (v : Fin b → α) :
    splitRight (joinFin u v) = v := by
  funext j
  simp [splitRight, joinFin, Fin.append, Fin.addCases]

def initRegs (R : Type*) [CommRing R] : Fin 2 → R[X] := ![1, X]

def tmplPoly {R : Type*} [CommRing R] :
    (n : ℕ) → {L : ℕ} → (Fin L → R[X]) → (Fin (tmplWidth n L) → R) → R[X]
  | 0, _, bs, z => linComb bs z
  | n + 1, L, bs, z =>
    let zL : Fin L → R := splitLeft (a := L) (b := L + tmplWidth n (L + 1)) z
    let zTail := splitRight (a := L) (b := L + tmplWidth n (L + 1)) z
    let zR : Fin L → R := splitLeft (a := L) (b := tmplWidth n (L + 1)) zTail
    let zRest : Fin (tmplWidth n (L + 1)) → R := splitRight (a := L) (b := tmplWidth n (L + 1)) zTail
    tmplPoly n (Fin.snoc bs (linComb bs zL * linComb bs zR)) zRest

def rawReal (m : ℕ) (z : Weights m) : ℝ[X] :=
  tmplPoly m (initRegs ℝ) z

def rawSymbolicQ (m : ℕ) : Polynomial (MvPolynomial (Fin (width m)) ℚ) :=
  tmplPoly m (initRegs (MvPolynomial (Fin (width m)) ℚ)) MvPolynomial.X

theorem linComb_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {L : ℕ} (bs : Fin L → R[X]) (w : Fin L → R) :
    (linComb bs w).map φ = linComb (fun i => (bs i).map φ) (φ ∘ w) := by
  simp [linComb, Polynomial.map_sum]

theorem tmplPoly_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    ∀ (n : ℕ) {L : ℕ} (bs : Fin L → R[X]) (z : Fin (tmplWidth n L) → R),
      (tmplPoly n bs z).map φ = tmplPoly n (fun i => (bs i).map φ) (φ ∘ z)
  | 0, _, bs, z => linComb_map φ bs z
  | n + 1, L, bs, z => by
    simp only [tmplPoly]
    rw [tmplPoly_map φ n]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc, linComb_map, Function.comp_def, splitLeft, splitRight]; rfl
    · simp [Fin.snoc]

theorem raw_evalQ (m : ℕ) (z : Weights m) :
    (rawSymbolicQ m).map (MvPolynomial.aeval z).toRingHom = rawReal m z := by
  refine (tmplPoly_map (MvPolynomial.aeval z).toRingHom m
    (initRegs (MvPolynomial (Fin (width m)) ℚ)) MvPolynomial.X).trans ?_
  unfold rawReal
  congr 1
  · funext i
    fin_cases i <;> simp [initRegs]
  · funext i
    exact MvPolynomial.aeval_X z i

private theorem linComb_mem_span {L : ℕ} (bs : Fin L → ℝ[X]) (w : Fin L → ℝ) :
    linComb bs w ∈ Submodule.span ℝ (Set.range bs) := by
  unfold linComb
  apply Submodule.sum_mem
  intro i _
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private theorem mem_span_to_linComb :
    ∀ {L : ℕ} (bs : Fin L → ℝ[X]) {p : ℝ[X]},
      p ∈ Submodule.span ℝ (Set.range bs) →
      ∃ w : Fin L → ℝ, linComb bs w = p
  | 0, bs, p, hp => by
    have h0 : Set.range bs = ∅ := Set.range_eq_empty bs
    rw [h0, Submodule.span_empty, Submodule.mem_bot] at hp
    exact ⟨Fin.elim0, by simp [linComb, hp]⟩
  | L + 1, bs, p, hp => by
    have hset : Set.range bs = insert (bs (Fin.last L)) (Set.range (Fin.init bs)) := by
      ext q
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨Fin.last L, rfl⟩
        · exact ⟨j.castSucc, rfl⟩
    rw [hset, Submodule.span_insert] at hp
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hp
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
    obtain ⟨w', rfl⟩ := mem_span_to_linComb (Fin.init bs) hv
    refine ⟨Fin.snoc w' c, ?_⟩
    unfold linComb
    rw [Fin.sum_univ_castSucc]
    simp [Fin.init, smul_eq_C_mul, add_comm]

private theorem range_snoc {α : Type*} {L : ℕ} (bs : Fin L → α) (x : α) :
    Set.range (Fin.snoc bs x) = Set.range bs ∪ {x} := by
  ext y
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.lastCases (by simp [Fin.snoc]) (fun j => Or.inl ⟨j, by simp [Fin.snoc]⟩) i
  · rintro (⟨j, rfl⟩ | rfl)
    · exact ⟨j.castSucc, by simp [Fin.snoc]⟩
    · exact ⟨Fin.last L, by simp [Fin.snoc]⟩

private theorem tmplPoly_computes :
    ∀ (n : ℕ) {L : ℕ} (bs : Fin L → ℝ[X]) (z : Fin (tmplWidth n L) → ℝ),
      Computes (Submodule.span ℝ (Set.range bs)) n (tmplPoly n bs z)
  | 0, _, bs, z => .finish (linComb_mem_span bs z)
  | n + 1, L, bs, z => by
    simp only [tmplPoly]
    let zL := splitLeft (a := L) (b := L + tmplWidth n (L + 1)) z
    let zTail := splitRight (a := L) (b := L + tmplWidth n (L + 1)) z
    let zR := splitLeft (a := L) (b := tmplWidth n (L + 1)) zTail
    let zRest := splitRight (a := L) (b := tmplWidth n (L + 1)) zTail
    apply Computes.gate (linComb_mem_span bs zL) (linComb_mem_span bs zR)
    have hih := tmplPoly_computes n (Fin.snoc bs (linComb bs zL * linComb bs zR)) zRest
    refine hih.linearImage (AlgHom.id ℝ ℝ[X]) _ ?_
    intro q hq
    rwa [range_snoc, Submodule.span_union] at hq

private theorem computes_to_tmplPoly :
    ∀ {n : ℕ} {V : Space ℝ} {p : ℝ[X]},
      Computes V n p →
      ∀ {L : ℕ} (bs : Fin L → ℝ[X]),
        V ≤ Submodule.span ℝ (Set.range bs) →
        ∃ z : Fin (tmplWidth n L) → ℝ, tmplPoly n bs z = p := by
  intro n V p hprog
  induction hprog with
  | finish hp =>
    intro L bs hV
    exact mem_span_to_linComb bs (hV hp)
  | @gate V m p f g hf hg rest ih =>
    intro L bs hV
    obtain ⟨zL, hzL⟩ := mem_span_to_linComb bs (hV hf)
    obtain ⟨zR, hzR⟩ := mem_span_to_linComb bs (hV hg)
    have hnext : V ⊔ Submodule.span ℝ {f * g} ≤
        Submodule.span ℝ (Set.range (Fin.snoc bs (f * g))) := by
      rw [range_snoc, Submodule.span_union]
      exact sup_le_sup_right hV _
    obtain ⟨zRest, hzRest⟩ := ih (Fin.snoc bs (f * g)) hnext
    refine ⟨joinFin zL (joinFin zR zRest), ?_⟩
    simp only [tmplPoly, splitLeft_joinFin, splitRight_joinFin, hzL, hzR, hzRest]

private theorem span_initRegs_eq_inputs :
    Submodule.span ℝ (Set.range (initRegs ℝ)) = inputs ℝ := by
  unfold inputs
  congr 1
  ext q
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [initRegs]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem raw_computes (m : ℕ) (z : Weights m) :
    Computes (inputs ℝ) m (rawReal m z) := by
  rw [← span_initRegs_eq_inputs]
  exact tmplPoly_computes m (initRegs ℝ) z

theorem raw_complete (m : ℕ) (p : ℝ[X]) :
    (∃ n ≤ m, Computes (inputs ℝ) n p) ↔ ∃ z : Weights m, rawReal m z = p := by
  constructor
  · rintro ⟨n, hn, hp⟩
    have hpad : Computes (inputs ℝ) m p := Spectra.pad hp hn
    rw [← span_initRegs_eq_inputs] at hpad
    exact computes_to_tmplPoly hpad (initRegs ℝ) le_rfl
  · rintro ⟨z, rfl⟩
    exact ⟨m, le_rfl, raw_computes m z⟩

private theorem computes_deg_le {V : Space ℝ} {n : ℕ} {p : ℝ[X]}
    (hprog : Computes V n p) :
    ∀ (B : ℕ), (∀ v ∈ V, v.natDegree ≤ B) → p.natDegree ≤ 2 ^ n * B := by
  induction hprog with
  | finish hp =>
    intro B hB
    simpa using hB _ hp
  | @gate V m p f g hf hg rest ih =>
    intro B hB
    have hstep : ∀ v ∈ V ⊔ Submodule.span ℝ {f * g}, v.natDegree ≤ 2 * B := by
      intro v hv
      obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      have h1 := natDegree_add_le u (c • (f * g))
      have h2 := (natDegree_smul_le c (f * g)).trans (natDegree_mul_le (p := f) (q := g))
      have := hB u hu
      have := hB f hf
      have := hB g hg
      omega
    have hd := ih (2 * B) hstep
    simpa only [pow_succ, Nat.mul_assoc] using hd

theorem raw_bound (m : ℕ) (z : Weights m) :
    (rawReal m z).natDegree ≤ 2 ^ m := by
  simpa using computes_deg_le (raw_computes m z) 1 inputs_degree_le_one

theorem universal_horner : ∀ k : ℕ, Universal k (k + 1)
  | 0 => initial le_rfl
  | k + 1 => (universal_horner k).one_more

theorem actual_horner (r : ℕ) (hr : 0 < r) (p : ℝ[X]) (hp : p.natDegree = r) :
    Computes (inputs ℝ) (r - 1) p := by
  have heq : r - 1 + 1 = r := Nat.sub_add_cancel hr
  exact universal_horner (r - 1) p (hp.trans heq.symm)

def paddedCoeff (r : ℕ) (v : Vec r) (k : ℕ) : ℝ :=
  if h : k < r + 1 then v ⟨k, h⟩ else 0

def exactGraph (m r : ℕ) (u : Vec r × Weights m) : Prop :=
  u.1 (Fin.last r) ≠ 0 ∧
    ∀ k : Fin (max r (2 ^ m) + 1), (rawReal m u.2).coeff k.val = paddedCoeff r u.1 k.val

theorem actual_outputs_iff (m r : ℕ) (v : Vec r) (hlead : v (Fin.last r) ≠ 0) :
    v ∈ RationalChart.outputs m r ↔ ∃ z : Weights m, exactGraph m r (v, z) := by
  constructor
  · rintro ⟨p, n, hn, hp, hd, hv⟩
    obtain ⟨z, hz⟩ := (raw_complete m p).mp ⟨n, hn, hp⟩
    refine ⟨z, hlead, ?_⟩
    intro k
    change (rawReal m z).coeff k.val = paddedCoeff r v k.val
    rw [hz]
    by_cases hk : k.val < r + 1
    · simp only [paddedCoeff, hk, ↓reduceDIte]
      exact (hv ⟨k.val, hk⟩).symm
    · simp only [paddedCoeff, hk, ↓reduceDIte]
      exact coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega)
  · rintro ⟨z, hz, hh⟩
    let p := rawReal m z
    have hp : Computes (inputs ℝ) m p := raw_computes m z
    have hpdeg : p.natDegree ≤ r := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro k hk
      by_cases hcap : k < max r (2 ^ m) + 1
      · have he := hh ⟨k, hcap⟩
        change p.coeff k = paddedCoeff r v k at he
        have hk' : ¬ (k < r + 1) := by omega
        simpa [paddedCoeff, hk'] using he
      · exact coeff_eq_zero_of_natDegree_lt ((raw_bound m z).trans_lt (by omega))
    have hrow (k : Fin (r + 1)) : p.coeff k.val = v k := by
      have he := hh ⟨k.val, by have := k.isLt; omega⟩
      change p.coeff k.val = paddedCoeff r v k.val at he
      simpa [paddedCoeff, k.isLt] using he
    have hpd : p.natDegree = r := natDegree_eq_of_le_of_coeff_ne_zero hpdeg
      (by change p.coeff (Fin.last r).val ≠ 0; rw [hrow]; exact hz)
    exact ⟨p, m, le_rfl, hp, hpd, fun i => (hrow i).symm⟩

end
end Ch6Upper.TypicalCost
