/-
  CONDITIONS FOR λ-ABSTRACTION

  The bodies of λ-abstracts.  Following Zalta, a property can be
  abstracted only from a condition without encoding subformulas: the
  Clark paradox shows that the property `[λx ∃F(xF ∧ ¬Fx)]` is
  inconsistent with comprehension for abstract objects
  (`Spec.Theory.no_unrestricted_abstraction`).  A shallow embedding
  cannot express "without encoding" for Lean predicates, so conditions
  are given by a syntax that has no encoding constructor: exemplification
  of a property, concreteness, obtaining of a proposition, negation,
  conjunction, quantification over objects and over properties, and
  necessity.

  Quantification over properties is second order, and impredicative:
  `∀F φ` ranges over every property, including those abstracted from
  conditions that themselves quantify over properties.  It is written
  in higher-order abstract syntax: the body is a Lean function from
  properties to conditions, so no property variables are needed.  Such
  a body may inspect the property it is given, but never the object of
  which the condition is evaluated, which enters only through object
  variables; the model in Model/Satisfiable.lean shows that β-conversion
  for all these conditions is consistent with the other axioms.

  Variables are natural numbers.  A λ-abstract binds every free
  variable of its body: `x` exemplifies `[λ φ]` at `v` when φ holds at
  `v` with every variable denoting `x`.

  The file imports nothing, so that the development, the model and
  `Spec.Theory` share the same type of conditions.
-/

namespace Spec

/-- Conditions without encoding, over properties P and propositions Q. -/
inductive Cond (P Q : Type) where
  /-- The value of a variable exemplifies a property. -/
  | ex   : Nat → P → Cond P Q
  /-- The value of a variable is concrete. -/
  | conc : Nat → Cond P Q
  /-- A proposition obtains. -/
  | obt  : Q → Cond P Q
  | neg  : Cond P Q → Cond P Q
  | conj : Cond P Q → Cond P Q → Cond P Q
  /-- Quantification over all objects. -/
  | all  : Nat → Cond P Q → Cond P Q
  /-- Quantification over all properties, in higher-order abstract
      syntax. -/
  | allP : (P → Cond P Q) → Cond P Q
  /-- Necessity, over the universal relation. -/
  | box  : Cond P Q → Cond P Q

/-- The assignment that agrees with g except that it sends i to d. -/
def update {W : Type} (g : Nat → W) (i : Nat) (d : W) : Nat → W :=
  fun j => if j = i then d else g j

/-- Truth of a condition at an index under an assignment, given
    exemplification, concreteness and obtaining. -/
def Cond.eval {W P Q : Type} (Ex : W → W → P → Prop) (Conc : W → W → Prop)
    (Ob : W → Q → Prop) : Cond P Q → W → (Nat → W) → Prop
  | .ex i F,   v, g => Ex v (g i) F
  | .conc i,   v, g => Conc v (g i)
  | .obt p,    v, _ => Ob v p
  | .neg φ,    v, g => ¬ Cond.eval Ex Conc Ob φ v g
  | .conj φ ψ, v, g => Cond.eval Ex Conc Ob φ v g ∧ Cond.eval Ex Conc Ob ψ v g
  | .all i φ,  v, g => ∀ d : W, Cond.eval Ex Conc Ob φ v (update g i d)
  | .allP k,   v, g => ∀ F : P, Cond.eval Ex Conc Ob (k F) v g
  | .box φ,    _, g => ∀ u : W, Cond.eval Ex Conc Ob φ u g

end Spec
