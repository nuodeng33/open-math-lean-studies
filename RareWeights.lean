module

public import RareRays
public import AtomicLaw

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace Classical
namespace Dictionary.Rare
variable {t l : ℕ}


scoped instance eventSpace (t l : ℕ) : MeasurableSpace (Event t l) := ⊤
scoped instance eventSingle (t l : ℕ) : MeasurableSingletonClass (Event t l) :=
  ⟨fun _ => trivial⟩

def a (t l : ℕ) : ℝ := 1/((2 : ℕ) : ℝ)^(width t l+3)
def b (t l : ℕ) : ℝ := 1/(4*(t:ℝ)^2*l)
def c (t l : ℕ) : ℝ :=
  (1 - a t l - t*b t l - t*l*(t-1:ℝ)*b t l)/t

def p : Event t l → ℝ
  | .inl (.inl none) => a t l
  | .inl (.inl (some _)) => (t-1:ℝ)*b t l
  | .inl (.inr _) => c t l
  | .inr _ => b t l

theorem a_bound (t l : ℕ) : 0 < a t l ∧ a t l ≤ 1/8 := by
  unfold a 
  refine ⟨by positivity,one_div_le_one_div_of_le (by norm_num) ?_⟩
  have hs := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 3 ≤ width t l+3 by omega)
  norm_num at hs ⊢
  exact hs

theorem b_pos (ht : 2 ≤ t) (hl : 1 ≤ l) : 0 < b t l := by
  unfold b
  have : 0 < t := by omega
  positivity

theorem c_bound (ht : 2 ≤ t) (hl : 1 ≤ l) : 1/(4*(t:ℝ)) ≤ c t l := by
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 < (t:ℝ) := by linarith
  have hq : 0 < (l:ℝ) := by linarith
  have h1 : (t:ℝ)*b t l ≤ 1/4 := by
    unfold b; field_simp; nlinarith
  have h2 : (t:ℝ)*l*((t:ℝ)-1)*b t l ≤ 1/4 := by
    unfold b; field_simp; linarith
  unfold c
  rw [le_div_iff₀ hp]
  have hx : 1/(4*(t:ℝ))*t = 1/4 := by field_simp
  linarith [(a_bound t l).2]

theorem prob_pos (ht : 2 ≤ t) (hl : 1 ≤ l) (x : Event t l) : 0 < p x := by
  rcases x with x|g
  · rcases x with i|g
    · rcases i with _|h
      · exact (a_bound t l).1
      have hx : 1 < (t:ℝ) := by exact_mod_cast (show 1 < t by omega)
      exact mul_pos (sub_pos.mpr hx) (b_pos ht hl)
    have : 0 < t := by omega
    exact lt_of_lt_of_le (by positivity) (c_bound ht hl)
  exact b_pos ht hl

theorem normalized (ht : 2 ≤ t) (l : ℕ) : ∑ x : Event t l, p x = 1 := by
  have hp : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [p,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,c]
  field_simp; ring

def distribution (t l : ℕ) := Table.law (p (t:=t) (l:=l))

theorem probability (ht : 2 ≤ t) (hl : 1 ≤ l) : IsProbabilityMeasure (distribution t l) :=
  Table.law_prob (fun x => (prob_pos ht hl x).le) (normalized ht l)

def support : Event t l → Finset (Atom t l)
  | .inl i => {i}
  | .inr g => insert center (Finset.univ.image (partner g))

theorem partner_mem (g h : Fin t) (j : Fin l) :
    partner h j ∈ support (Sum.inr g) ↔ h = g := by
  simp [support,partner,center,eq_comm]

theorem size_bound (x : Event t l) : (support x).card ≤ l+1 := by
  cases x with
  | inl i => simp [support]
  | inr g =>
    have hi : Function.Injective (partner (l:=l) g) := by
      intro i j h; simpa [partner] using h
    rw [support,Finset.card_insert_of_notMem (by simp [partner,center]),
      Finset.card_image_of_injective _ hi,Finset.card_univ,Fintype.card_fin]

#print axioms probability
end Dictionary.Rare
