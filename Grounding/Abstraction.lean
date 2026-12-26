import Grounding.Truth
import Grounding.AbstractObjects

/-
  λ-ABSTRACTION

  Properties can be abstracted from conditions without encoding
  subformulas (`lam`, Grounding/Ontology.lean), and their exemplification
  conditions are given by β-conversion (`beta_lam`, Grounding/Truth.lean).
  The vacuous property `VAC p` is the special case `[λy p]`.

  * Zalta's ordinary and abstract objects are defined by the properties
    `[λx ◊E!x]` and `[λx ¬◊E!x]`.  These are properties of the theory:
    an object exemplifies them exactly when it is ordinary, respectively
    abstract (`exemplifies_ordinary_iff`, `exemplifies_abstract_iff`).
  * Properties are closed under complement and conjunction
    (`exemplifies_compl_iff`, `exemplifies_meet_iff`).
  * Encoding and exemplification come apart: the abstract object that
    encodes exactly the property of being concrete does not exemplify it
    at any index (`encodes_concreteness_not_exemplifies`).
  * Conditions may quantify over properties, impredicatively.  Nothing
    exemplifies every property, and everything exemplifies some property
    (`not_exemplifies_everything`, `exemplifies_something`); if anything
    is contingent, nothing has all its properties necessarily
    (`no_superessential`, Situation/Specification.lean).
  * The restriction to conditions without encoding is necessary: a
    λ-operator on arbitrary propositional functions is inconsistent with
    comprehension, by the Clark paradox (`no_unrestricted_abstraction`,
    Situation/Specification.lean).
-/

open Spec (Cond)

/-- The property of being concrete, `[λx E!x]`. -/
noncomputable def concreteness : Property := lam (.conc 0)

/-- The property of being ordinary, `[λx ◊E!x]`. -/
noncomputable def ordinariness : Property := lam (.neg (.box (.neg (.conc 0))))

/-- The property of being abstract, `[λx ¬◊E!x]`. -/
noncomputable def abstractness : Property := lam (.neg (.neg (.box (.neg (.conc 0)))))

/-- The complement of a property, `[λx ¬Fx]`. -/
noncomputable def compl (F : Property) : Property := lam (.neg (.ex 0 F))

/-- The conjunction of two properties, `[λx Fx ∧ Gx]`. -/
noncomputable def meetP (F G : Property) : Property := lam (.conj (.ex 0 F) (.ex 0 G))

theorem exemplifies_concreteness_iff (v x : World) :
    Exemplifies v x concreteness ↔ Concrete v x :=
  beta_lam v x _

/-- An object exemplifies `[λx ◊E!x]`, at any index, exactly when it is
    ordinary. -/
theorem exemplifies_ordinary_iff (v x : World) :
    Exemplifies v x ordinariness ↔ O! x := by
  rw [ordinariness, beta_lam]
  exact not_congr (forall_congr' fun _ => ⟨fun h _ => h, fun h => h trivial⟩)

/-- An object exemplifies `[λx ¬◊E!x]`, at any index, exactly when it is
    abstract. -/
theorem exemplifies_abstract_iff (v x : World) :
    Exemplifies v x abstractness ↔ A! x := by
  rw [abstractness, beta_lam]
  exact not_congr (not_congr (forall_congr' fun _ => ⟨fun h _ => h, fun h => h trivial⟩))

/-- Whether an object exemplifies ordinariness does not depend on the
    index: ordinariness is a rigid property. -/
theorem ordinariness_rigid (v w x : World) :
    Exemplifies v x ordinariness ↔ Exemplifies w x ordinariness :=
  (exemplifies_ordinary_iff v x).trans (exemplifies_ordinary_iff w x).symm

theorem exemplifies_compl_iff (v x : World) (F : Property) :
    Exemplifies v x (compl F) ↔ ¬ Exemplifies v x F :=
  beta_lam v x _

theorem exemplifies_meet_iff (v x : World) (F G : Property) :
    Exemplifies v x (meetP F G) ↔ Exemplifies v x F ∧ Exemplifies v x G :=
  beta_lam v x _

/-- An abstract object never exemplifies concreteness. -/
theorem abstract_not_exemplifies_concreteness (v x : World) (hx : A! x) :
    ¬ Exemplifies v x concreteness := by
  rw [exemplifies_concreteness_iff]
  intro hc
  exact hx ((Diamond_iff_exists _ x).mpr ⟨v, trivial, hc⟩)

/-- Encoding without exemplification.  The abstract object that encodes
    exactly the property of being concrete does not exemplify it at any
    index: in Zalta's terms, it is concrete only in the encoding sense. -/
theorem encodes_concreteness_not_exemplifies :
    ∃ x : World, (∀ F, Enc x F ↔ F = concreteness) ∧
      ∀ v, ¬ Exemplifies v x concreteness := by
  obtain ⟨x, hx, henc⟩ := Comprehension (fun F => F = concreteness)
  exact ⟨x, henc, fun v => abstract_not_exemplifies_concreteness v x hx⟩

/-! ## Second-order conditions -/

/-- The property of exemplifying every property, `[λx ∀F Fx]`.  Its
    condition quantifies over all properties, itself included. -/
noncomputable def everything : Property := lam (.allP fun F => .ex 0 F)

/-- The property of exemplifying some property, `[λx ∃F Fx]`. -/
noncomputable def something : Property := lam (.neg (.allP fun F => .neg (.ex 0 F)))

/-- Nothing exemplifies every property: instantiate the quantifier with
    concreteness and with its complement. -/
theorem not_exemplifies_everything (v x : World) : ¬ Exemplifies v x everything := by
  intro h
  rw [everything, beta_lam] at h
  have h1 : Exemplifies v x concreteness := h concreteness
  have h2 : Exemplifies v x (compl concreteness) := h (compl concreteness)
  exact (exemplifies_compl_iff v x concreteness).mp h2 h1

/-- Everything exemplifies some property. -/
theorem exemplifies_something (v x : World) : Exemplifies v x something := by
  rw [something, beta_lam]
  intro h
  rcases Classical.em (Exemplifies v x concreteness) with hc | hc
  · exact h concreteness hc
  · exact h (compl concreteness) ((exemplifies_compl_iff v x concreteness).mpr hc)
