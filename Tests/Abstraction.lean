-- Tests/Abstraction.lean
import Grounding.Abstraction
import Situation.Specification
import Model.Satisfiable
import Spec.Check

-- β-conversion for arbitrary conditions without encoding, with the
-- vacuous case as an instance.
example (v x : World) (φ : Spec.Cond Property Propn) (p : Propn) :
    (Exemplifies v x (lam φ) ↔ Holds φ v (fun _ => x)) ∧
    (Exemplifies v x (VAC p) ↔ Obtains v p) :=
  ⟨beta_lam v x φ, beta_VAC v x p⟩

-- Zalta's ordinary and abstract objects are given by properties.
example (v x : World) :
    (Exemplifies v x ordinariness ↔ O! x) ∧ (Exemplifies v x abstractness ↔ A! x) :=
  ⟨exemplifies_ordinary_iff v x, exemplifies_abstract_iff v x⟩

-- An abstract object encodes concreteness without exemplifying it.
example : ∃ x : World, (∀ F, Enc x F ↔ F = concreteness) ∧
    ∀ v, ¬ Exemplifies v x concreteness :=
  encodes_concreteness_not_exemplifies

#print axioms encodes_concreteness_not_exemplifies

-- The Clark paradox: λ-abstraction from arbitrary propositional
-- functions is inconsistent, in every theory.
example (T : Spec.Theory) (p : T.Propn) :
    ¬ ∃ L : (T.World → T.Propn) → T.Property,
      ∀ (v x : T.World) (f : T.World → T.Propn),
        T.Exemplifies v x (L f) ↔ T.Obtains v (f x) :=
  T.no_unrestricted_abstraction p

#check_only_core_axioms Spec.Theory.no_unrestricted_abstraction

-- In the model, properties are not propositions.
#check_only_core_axioms Model.nonvacuous_property
