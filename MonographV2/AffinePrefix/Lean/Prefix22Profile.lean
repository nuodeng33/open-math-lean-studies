import Prefix22Finite
import StructureCompetition.PrefixFamilies.ZeroMenu
import StructureCompetition.PrefixFamilies.Max22
open StructureCompetition.PrefixFamilies
namespace MF25.Prefix22
/-- Fixed finite nonempty menus: all six exact open and dense maxima of PREFIX-CONTACT. -/
theorem finite_profile {Θ : Set Parameters} (fin : Θ.Finite) (ne : Θ.Nonempty) :
    (IsGreatest {r | hasOpen Θ 0 r} 2 ∧ IsGreatest {r | hasDense Θ 0 r} 2) ∧
    (IsGreatest {r | hasOpen Θ 1 r} 12 ∧ IsGreatest {r | hasDense Θ 1 r} 12) ∧
    (IsGreatest {r | hasOpen Θ 2 r} 22 ∧ IsGreatest {r | hasDense Θ 2 r} 20) :=
  ⟨zero_maxima fin ne,twelve_maxima ne,max_degree_finite_menu_22 Θ ne fin,finite_dense_max fin ne⟩
#print axioms finite_profile
end MF25.Prefix22
