-- Tests/Correspondence.lean
import Modality.Operators
import Modality.ActualityLogic
import Spec.Check

open Correspondence

-- Each schema corresponds to its frame condition, on any frame.
example (W : Type) (R : W → W → Prop) :
    (Valid (schemaT R) ↔ Reflexive R) ∧ (Valid (schema4 R) ↔ Transitive R) ∧
    (Valid (schemaB R) ↔ Symmetric R) ∧ (Valid (schema5 R) ↔ Euclidean R) :=
  ⟨T_iff_reflexive R, four_iff_transitive R, B_iff_symmetric R, five_iff_euclidean R⟩

-- The S5 schemas hold on a frame that is not universal.
example : Valid (schemaT twoCells) ∧ ¬ Universal twoCells :=
  ⟨S5_not_universal.1, S5_not_universal.2.2⟩

-- The development's operators are those of the general theory over R.
example (p : World → Prop) (w : World) : □ p w ↔ box R p w := Iff.rfl

open ActualityLogic in
-- S5 and universal models agree on real-world validity, and on general
-- validity without 𝒜, but not on general validity with 𝒜.
example (a : Nat) :
    (∀ φ : Formula Nat, RWValid S5Models φ ↔ RWValid UniversalModels φ) ∧
    GValid UniversalModels (.impl (.act (.atom a)) (Formula.dia (.atom a))) ∧
    ¬ GValid S5Models (.impl (.act (.atom a)) (Formula.dia (.atom a))) :=
  ⟨rwValid_S5_iff_universal, act_imp_dia_gValid_universal a, act_imp_dia_not_gValid_S5 a⟩

#check_only_core_axioms Correspondence.T5_iff_equivalence
#check_only_core_axioms Correspondence.T4B_iff_equivalence
#check_only_core_axioms Correspondence.D_iff_serial
#check_only_core_axioms Correspondence.box_iff_cell
#check_only_core_axioms ActualityLogic.rwValid_S5_iff_universal
#check_only_core_axioms ActualityLogic.gValid_S5_iff_universal
#check_only_core_axioms ActualityLogic.gValid_S5_strictly_stronger
