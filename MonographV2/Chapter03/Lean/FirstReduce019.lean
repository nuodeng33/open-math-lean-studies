import FirstUpper019
import FirstResidueDirections
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Ideal.Maximal

/-! Reduction over every extension of the prime field. The converse uses
a maximal ideal and its residue field. In particular the test is not
restricted to rational points over the finite field. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
variable {K : Type} [Field K]

def back (z : ℕ → K) (u : K) (i : ℕ) :=
  if i=5 then u else if i=7 then S z u else if i=8 then R z u else if i=9 then J z u else z i

private theorem monomial_stable (z : ℕ → K) (u : K) :
    ∀ n j k, j+n≤5 → evalMKey (back z u) n j k=evalMKey z n j k
  | 0,_,_,_ => rfl
  | n+1,j,k,h => by
    have h1 : back z u j=z j := by
      unfold back
      split_ifs <;> first | rfl | omega
    change back z u j^(k%32)*evalMKey (back z u) n (j+1) (k/32) =
      z j^(k%32)*evalMKey z n (j+1) (k/32)
    rw [h1,monomial_stable z u n (j+1) (k/32) (by omega)]

private theorem sum_stable (z : ℕ → K) (u : K) :
    ∀ p : Terms, evalSPoly 5 (back z u) p=evalSPoly 5 z p
  | [] => rfl
  | (k,c)::p => by
      change (c:K)*evalMKey (back z u) 5 0 k+evalSPoly 5 (back z u) p =
        (c:K)*evalMKey z 5 0 k+evalSPoly 5 z p
      rw [monomial_stable z u 5 0 k (by decide),sum_stable z u p]

private theorem low_stable (z : ℕ → K) (u : K) (i : ℕ) :
    low (back z u) i=low z i := sum_stable z u _

private theorem restore (z : ℕ → K) (u : K)
    (h : z 5=u) (hs : z 7=S z u) (hr : z 8=R z u) (hc : z 9=J z u) :
    back z u=z := by
  funext i
  unfold back
  split_ifs with hi hi hi hi
  · rw [hi,h]
  · rw [hi,hs]
  · rw [hi,hr]
  · rw [hi,hc]
  · rfl

def Bottom (z : ℕ → K) := ∀ i, 5 ≤ i → i<11 → row z i=0
def Pivot (z : ℕ → K) :=
  z 1≠0 ∧ D z≠0 ∧ E z=0 ∧ Bottom (back z (U z))
def Singular (z : ℕ → K) :=
  z 1≠0 ∧ D z=0 ∧ E z=0 ∧ B z=0 ∧ Bottom (back z (z 5))
def Axis (z : ℕ → K) :=
  z 1=0 ∧ E z=0 ∧ low z 1+z 2*z 5=0 ∧ low z 2+z 4*z 5=0 ∧ D z*z 5= -B z ∧
    low z 4+2*z 7*z 8=0 ∧ Bottom z

theorem eleven_rows (z : ℕ → K) :
    (∀ t ∈ orig, evalSPoly 10 z (unpackSPoly 2502 t) = 0) ↔ High z ∧ Bottom z := by
  have hl : orig.length=11 := by decide +kernel
  constructor
  · intro h
    have hr (i : ℕ) (hi : i<11) : row z i=0 := by
      have hlen : i<orig.length := hl.symm ▸ hi
      unfold row raw
      rw [←List.getElem_eq_getD (h:=hlen)]
      exact h _ (List.getElem_mem hlen)
    exact ⟨⟨hr 0 (by decide),hr 1 (by decide),hr 2 (by decide),
      hr 3 (by decide),hr 4 (by decide)⟩,fun i _ hi => hr i hi⟩
  · rintro ⟨⟨h0,h1,h2,h3,h4⟩,h5⟩ t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
    rw [List.getElem_eq_getD 0]
    change row z i=0
    have hi' : i<11 := by omega
    by_cases h : 5 ≤ i
    · exact h5 i h hi'
    have hi4 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
    rcases hi4 with rfl|rfl|rfl|rfl|rfl <;> assumption

variable [CharP K 31]

private theorem recover_high (z : ℕ → K) (u : K) (hx : z 1≠0)
    (he : E z=0) (hu : D z*u= -B z) : High (back z u) := by
  rw [pivot_iff _ (show back z u 1≠0 from hx)]
  refine ⟨he,?_,?_,?_,?_⟩
  · unfold B
    rw [low_stable,low_stable,low_stable]
    exact hu
  · unfold S
    rw [low_stable]
    rfl
  · unfold R
    rw [low_stable]
    rfl
  · unfold J C S R
    simp only [low_stable]
    rfl

/-- Both directions, including reconstruction of u, s, r and c when xD is nonzero.
All three branches retain the same six low rows. -/
theorem solution_iff :
    (∃ z : ℕ → K, ∀ t ∈ orig, evalSPoly 10 z (unpackSPoly 2502 t)=0) ↔
    ∃ z : ℕ → K, Pivot z ∨ Singular z ∨ Axis z := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨high,low⟩ := (eleven_rows z).mp h
    refine ⟨z,?_⟩
    by_cases hx : z 1=0
    · obtain ⟨he,hs,hr,hu,hc⟩ := (pivot_zero z hx).mp high
      exact Or.inr (Or.inr ⟨hx,he,hs,hr,hu,hc,low⟩)
    by_cases hd : D z=0
    · obtain ⟨he,hb,hs,hr,hc⟩ := (pivot_degenerate z hx hd).mp high
      exact Or.inr (Or.inl ⟨hx,hd,he,hb,by rw [restore z _ rfl hs hr hc]; exact low⟩)
    obtain ⟨he,hu,hs,hr,hc⟩ := (pivot_open z hx hd).mp high
    exact Or.inl ⟨hx,hd,he,by rw [restore z _ hu hs hr hc]; exact low⟩
  · rintro ⟨z,h|h|h⟩
    · obtain ⟨hx,hd,he,low⟩ := h
      have hu : D z*U z= -B z := by rw [mul_comm]; exact (eq_div_iff hd).mp (rfl : U z=U z)
      exact ⟨back z (U z),(eleven_rows _).mpr ⟨recover_high z _ hx he hu,low⟩⟩
    · obtain ⟨hx,hd,he,hb,low⟩ := h
      have hu : D z*z 5= -B z := by rw [hd,zero_mul,hb,neg_zero]
      exact ⟨back z (z 5),(eleven_rows _).mpr ⟨recover_high z _ hx he hu,low⟩⟩
    · obtain ⟨hx,he,hs,hr,hu,hc,low⟩ := h
      exact ⟨z,(eleven_rows _).mpr ⟨(pivot_zero z hx).mpr ⟨he,hs,hr,hu,hc⟩,low⟩⟩

abbrev Poly := MvPolynomial (Fin 10) (ZMod 31)
def ideal : Ideal Poly := Ideal.span (Reduction.generators 31 10 2502 orig)

theorem ideal_iff :
    (1:Poly) ∈ ideal ↔ ∀ (F : Type) [Field F] [CharP F 31] [Algebra (ZMod 31) F],
      ¬∃ z : ℕ → F, Pivot z ∨ Singular z ∨ Axis z := by
  constructor
  · intro h F _ _ _ hp
    obtain ⟨z,hz⟩ := solution_iff.mpr hp
    exact Reduction.unit_exclusion z hz h
  intro h
  by_contra h1
  have hn : ideal ≠ ⊤ := by
    intro h2
    exact h1 (by rw [h2]; exact Submodule.mem_top)
  obtain ⟨I,hm,hi⟩ := Ideal.exists_le_maximal ideal hn
  let : I.IsMaximal := hm
  let F := Poly ⧸ I
  let : Field F := Ideal.Quotient.field I
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  let : CharP F 31 := charP_of_injective_algebraMap (algebraMap (ZMod 31) F).injective 31
  apply h F
  rw [←solution_iff]
  let x : ℕ → F := fun j =>
    if hj : j < 10 then Ideal.Quotient.mk I (MvPolynomial.X ⟨j, hj⟩) else 0
  have hx : (fun j : Fin 10 => x j.val) =
      fun j : Fin 10 => Ideal.Quotient.mk I (MvPolynomial.X j) := by
    funext j; simp [x, j.isLt]
  have ha : MvPolynomial.aeval (fun j : Fin 10 => Ideal.Quotient.mk I (MvPolynomial.X j)) =
      Ideal.Quotient.mkₐ (ZMod 31) I := by
    ext j; simp
  refine ⟨x,?_⟩
  intro t ht
  rw [←aeval_spolyToMvPoly (p:=31) 10 x,hx,ha]
  change Ideal.Quotient.mk I (spolyToMvPoly 31 10 (unpackSPoly 2502 t))=0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hi (Ideal.subset_span ⟨t,ht,rfl⟩))

#print axioms eleven_rows
#print axioms solution_iff
#print axioms ideal_iff
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut
