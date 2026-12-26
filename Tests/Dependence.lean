-- Tests/Dependence.lean
import Grounding.Dependence
import Model.Satisfiable
import Spec.Check

-- Parthood and dependence are rigid and never contingent.
example (s s' w : World) :
    ((s ⊴ s') → □ (fun _ => s ⊴ s') w) ∧
    ((s ≺ s') → □ (fun _ => s ≺ s') w) ∧
    ¬ Contingent (fun _ => s ⊴ s') w ∧ ¬ Contingent (fun _ => s ≺ s') w :=
  ⟨partOf_rigid s s' w, depends_rigid s s' w,
   partOf_not_contingent s s' w, depends_not_contingent s s' w⟩

-- On situations, dependence is converse parthood, and it implies that
-- necessarily a situation does not obtain without what it depends on.
example (s s' w : World) (hs : Situation s) (hs' : Situation s') (hdep : s ≺ s') :
    (s' ⊴ s) ∧ □ (fun v => ObtainsAt s v → ObtainsAt s' v) w ∧
    (Actual s → Actual s') ∧ (Possible s → Possible s') :=
  ⟨(depends_iff_part s s' hs).mp hdep, depends_box_obtains s s' hs hs' hdep w,
   depends_actual s s' hs hs' hdep, depends_possible s s' hs hs' hdep⟩

-- The rigidity results use only the primitive vocabulary of the
-- development, none of its substantive axioms.
#print axioms partOf_rigid
#print axioms depends_rigid
#print axioms depends_iff_part

-- The modal reading of dependence rests on the truth axioms.
#print axioms depends_box_obtains

-- The converse fails: modal dependence without ontological dependence.
#check_only_core_axioms Model.modal_dependence_not_dependence
