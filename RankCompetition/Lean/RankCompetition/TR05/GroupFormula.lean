import RankCompetition.TR05.GroupSplit

/-!
Compute the mixed summand in the actual TR-06 pivot coordinates in
two ways, and identify the two directional derivatives.
-/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06 NLA.TR06.Segre Finset
open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
namespace RankCompetition.TR05.Pair.Block

variable {d r : ℕ} {n : Fin d → ℕ} {p : Entry n} (S : Finset (Fin d))


theorem variation_line (g v : Directions n) (q : Entry n) :
    HasDerivAt (fun s : ℝ => ∏ j, (g j (q j) + s*v j (q j)))
      (OuterVariation g v q) 0 := by
  have h := HasDerivAt.fun_finsetProd (u:=univ)
    (f:=fun j s => g j (q j) + s * v j (q j)) (f':=fun j => v j (q j))
    (fun j _ => Chart.line _ _)
  simp only [zero_mul,add_zero,smul_eq_mul] at h
  convert h using 1
  change (∑ j, ∏ i, if i=j then v i (q i) else g i (q i)) = _
  refine sum_congr rfl fun j hj => ?_
  rw [←prod_erase_mul _ _ hj]
  simp only [ite_true]
  congr 1
  exact prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1

theorem moved (w : Space p r) (a b : Fin r) (u : ℝ) (q : Cell n S) :
    (chart p S).val (read S w b + u • read S w a) q =
      ∏ j : S, (base w b j (q j) + u * move w a j (q j)) := by
  rw [val_eq]
  refine prod_congr rfl fun j _ => ?_
  by_cases e : q j = p j
  · simp [e,move_pivot]
  simp [read,base,factor,anchors,move,e]

theorem variation (w : Space p r) (a b : Fin r) (l : Cell n S) (q : Cell n Sᶜ) :
    OuterVariation (base w b) (move w a) (join S l q) =
      (chart p S).touch (chart p Sᶜ) (read S w b) (read S w a)
        (read Sᶜ w b) (read Sᶜ w a) l q := by
  apply (variation_line (base w b) (move w a) (join S l q)).unique
  apply ((chart p S).tensor_line (chart p Sᶜ) (read S w b) (read S w a)
    (read Sᶜ w b) (read Sᶜ w a) l q).congr_of_eventuallyEq
  apply Filter.Eventually.of_forall
  intro u
  dsimp only
  rw [Chart.tensor,moved,moved]
  exact factor_join S (fun j t => base w b j t + u * move w a j t) l q

def labels (a b : Fin r) (hab : a ≠ b) : Labels (Fin r) :=
  ⟨a,b,ordinary a b,hab,by simp [ordinary],by simp [ordinary]⟩

theorem ord_card {a b : Fin r} (hab : a ≠ b) :
    2 + (ordinary a b).card = r := by
  have he : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm,mem_univ _⟩
  unfold ordinary
  rw [card_erase_of_mem he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have := Fin.val_ne_of_ne hab
  omega

theorem formula {a b : Fin r} (hab : a ≠ b) (w : Space p r)
    (l : Cell n S) (q : Cell n Sᶜ) :
    boundary a b w (join S l q) =
      (chart p S).packet (chart p Sᶜ) (labels a b hab)
        (read S w) (read Sᶜ w) (amps w) l q := by
  have hb : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm,mem_univ _⟩
  have he : boundary a b w = OuterVariation (base w b) (move w a) +
      (summands (anchors p r) w b + ∑ i ∈ ordinary a b, summands (anchors p r) w i) := by
    unfold boundary ordinary
    rw [←add_sum_erase _ _ (mem_univ a),←add_sum_erase _ _ hb]
    simp only [ite_true,ite_eq_right hab.symm]
    congr 2
    refine sum_congr rfl ?_
    intro i hi
    simp [(mem_erase.mp (mem_erase.mp hi).2).1]
  rw [he]
  simp only [PiLp.add_apply,WithLp.ofLp_sum,Finset.sum_apply,variation,summand,Chart.packet,labels]

end RankCompetition.TR05.Pair.Block
