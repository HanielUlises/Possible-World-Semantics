-- Tests/Exemplification.lean
import Grounding.Truth
import Model.Satisfiable
import Spec.Check

-- Obtaining is exemplification of the vacuous property, by any object,
-- and truth in an object is encoding of it.
example (v x : World) (hx : Object x) (p : Propn) :
    (Obtains v p ↔ Exemplifies v x (VAC p)) ∧ ((x ⊨ p) ↔ Enc x (VAC p)) :=
  ⟨obtains_iff_exemplifies v x p, TrueIn_iff_Enc x hx p⟩

-- `VAC_congr` is a theorem, derived from β-conversion.
example : ∀ (p q : Propn), VAC p = VAC q → ∀ v : World, Obtains v p ↔ Obtains v q :=
  VAC_congr

#print axioms VAC_congr

-- It holds in every theory, hence in the model.
example (T : Spec.Theory) (p q : T.Propn) (h : T.VAC p = T.VAC q) (v : T.World) :
    T.Obtains v p ↔ T.Obtains v q :=
  T.VAC_congr p q h v

-- In the model, encoding and exemplification come apart.
#check_only_core_axioms Model.encoding_exemplification_differ
