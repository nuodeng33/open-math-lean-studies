module

public import RankCompetition.TR05.BandInsert

/-!
Barycentric coordinates for the added mode. Every row participates
in the rank test, including the one at the pivot.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence.Band

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Chart
variable {K Q : Type}

open RankCompetition.TR05.Group.Block
namespace Insert
variable {d : ℕ} {n : Fin d → ℕ} (p : Full n) (S : Finset (Fin d)) (i : Fin d)

def rate (b : Fin (n i)) : Big p S i →ₗ[ℝ] ℝ :=
  if b = p i then -(∑ a, head p S i a) else head p S i b

def tone (b : Fin (n i)) (x : Big p S i) := (if b = p i then 1 else 0) + rate p S i b x

def read (b : Fin (n i)) :
    (Cell n (insert i S) → ℝ) →ₗ[ℝ] (Cell n S → ℝ) :=
  LinearMap.pi fun q => LinearMap.proj (join p S i b q)

def proj (b : Fin (n i)) :=
  if b = p i then read p S i b - ∑ a, (if a = p i then 0 else read p S i a)
  else read p S i b

theorem read_val (hi : i ∉ S) (x : Big p S i) (b : Fin (n i)) :
    read p S i b ((chart p (insert i S)).val x) =
      (if b = p i then 1 else head p S i b x) • (chart p S).val (lower p S i x) :=
  funext (split p S i hi x b)

theorem factor (hi : i ∉ S) (x : Big p S i) (b : Fin (n i)) :
    proj p S i b ((chart p (insert i S)).val x) =
      tone p S i b x • (chart p S).val (lower p S i x) := by
  by_cases h : b = p i
  · subst b
    have e (a : Fin (n i)) :
        (if a = p i then 0 else read p S i a) ((chart p (insert i S)).val x) =
        head p S i a x • (chart p S).val (lower p S i x) := by
      by_cases h' : a = p i
      · simp [h',head]
      rw [ite_eq_right h',read_val p S i hi,ite_eq_right h']
    simp only [proj,ite_true,LinearMap.add_apply,LinearMap.sum_apply,e,
      read_val p S i hi,tone,rate,LinearMap.neg_apply,add_smul,one_smul,neg_smul,
      sum_smul,sub_eq_add_neg]
  simp [proj,tone,rate,h,read_val p S i hi]

theorem color (hi : i ∉ S) (a b : Fin (n i)) (x : Rest p S) :
    tone p S i a (put p S i b x) = if a = b then 1 else 0 := by
  by_cases h : a = p i
  · have hsum :
        (∑ c, head p S i c (put p S i b x)) = if b = p i then 0 else 1 := by
      rw [sum_eq_single b]
      · simp [head_put p S i hi]
      · intro c _ hne
        simp [head_put p S i hi,hne]
      simp
    subst a
    simp only [tone,rate,ite_true,LinearMap.neg_apply,LinearMap.sum_apply,hsum]
    by_cases he : b = p i
    · simp [he]
    simp [he,Ne.symm he]
  simp [tone,rate,h,head_put p S i hi]

theorem clear (hi : i ∉ S) (b : Fin (n i)) (x : Rest p S) :
    rate p S i b (put p S i (p i) x) = 0 := by
  have he := color p S i hi b (p i) x
  unfold tone at he
  exact add_left_cancel (he.trans (add_zero _).symm)

theorem sum_rates (v : Big p S i) : (∑ b, rate p S i b v) = 0 := by
  rw [← add_sum_erase _ _ (mem_univ (p i))]
  have h (b) (hb : b ∈ univ.erase (p i)) : rate p S i b v = head p S i b v := by
    rw [rate,ite_eq_right (mem_erase.mp hb).1]
  rw [sum_congr rfl h]
  simp only [rate,ite_true,LinearMap.neg_apply,LinearMap.sum_apply]
  rw [← add_sum_erase _ _ (mem_univ (p i))]
  simp [head]

def frame (hi : i ∉ S) : Split (chart p (insert i S)) (chart p S) (Fin (n i)) where
  tail := lower p S i
  proj := proj p S i
  tone := tone p S i
  rate := rate p S i
  paint := put p S i
  place := put p S i (p i)
  factor := fun b x => factor p S i hi x b
  affine := by intro b x y t; simp [tone,add_assoc]
  color := by
    intro b j x
    rw [color p S i hi]
    split <;> simp_all only
  clear := clear p S i hi
  paint_tail := lower_put p S i
  place_tail := lower_put p S i (p i)
  last := by
    intro b w hw
    have he := sum_rates p S i w
    rwa [sum_eq_single_of_mem b (mem_univ _) (fun a _ ha => hw a ha)] at he
  zero := by
    intro v hv hl
    apply unique p S i v _ hl
    intro b
    by_cases h : b = p i
    · simp [head,h]
    simpa only [rate,ite_eq_right h] using hv b

end Insert

end RankCompetition.TR05.Confluence.Band
