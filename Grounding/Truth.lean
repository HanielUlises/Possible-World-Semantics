import Grounding.Objects
import Grounding.Propositions

/-
  TRUTH IN SITUATIONS

  Truth-in is constrained by axioms connecting it to
  propositional encoding via properties, following the
  Prover9 axiomatization used in the metatheoretic proofs.
-/

/--
  Truth of a proposition in a situation (or world).
-/
axiom TrueIn : World → Propn → Prop

notation:30 x " ⊨ " p => TrueIn x p

/--
  Propositional encoding via properties.

  A proposition p is encoded in an object x iff there exists
  a property F such that F = VAC p and x encodes F.
-/
axiom Encp_def :
  ∀ x : World, ∀ p : Propn,
    Object x →
      (Encp x p ↔
        ∃ F : Property, F = VAC p ∧ Enc x F)

/--
  Truth reduces to propositional encoding.
-/
axiom TrueIn_def :
  ∀ x : World, ∀ p : Propn,
    Object x →
      ((x ⊨ p) ↔ Encp x p)

/-
  OBTAINING AT AN INDEX

  Situated truth `s ⊨ p` is partial: a situation may leave a
  proposition undecided.  The classical truth clauses therefore do
  not belong to `⊨`.  They govern a separate relation, `Obtains v p`,
  read "p is the case at index v", where indices are the points over
  which □ and ◊ quantify.  Worlds are then characterised as the
  situations whose truths could coincide with what obtains
  (`Worldhood`), and the classical behaviour of `⊨` at worlds is
  derived rather than postulated (Situation/Worlds.lean).

  Stating the classical clauses for `⊨` at every situation forces
  every situation to decide every proposition, and together with the
  meet axioms collapses all situations into one.
-/

/-- p is the case at index v (truth simpliciter, relative to v). -/
axiom Obtains : World → Propn → Prop

/-- Negation is classical at an index. -/
axiom Obtains_neg :
  ∀ (v : World) (p : Propn),
    Obtains v (¬ₚ p) ↔ ¬ Obtains v p

/-- Conjunction is classical at an index. -/
axiom Obtains_conj :
  ∀ (v : World) (p q : Propn),
    Obtains v (p ∧ₚ q) ↔ Obtains v p ∧ Obtains v q

/-- Disjunction is classical at an index. -/
axiom Obtains_disj :
  ∀ (v : World) (p q : Propn),
    Obtains v (p ∨ₚ q) ↔ Obtains v p ∨ Obtains v q

/-- Implication is material at an index. -/
axiom Obtains_impl :
  ∀ (v : World) (p q : Propn),
    Obtains v (p →ₚ q) ↔ (Obtains v p → Obtains v q)

/-
  EXEMPLIFICATION

  Objects stand in two predicative relations to properties.  They
  encode properties (`Enc`), which does not vary with the index, and
  they exemplify them at an index (`Exemplifies v x F`, "x exemplifies
  F at v").  Truth in a situation is encoding of vacuous properties
  (`TrueIn_iff_Enc`); obtaining at an index is exemplification of them
  (`obtains_iff_exemplifies`).  The partiality of the one and the
  classical behaviour of the other are thus the difference between
  encoding and exemplification.
-/

/-- x exemplifies F at index v. -/
axiom Exemplifies : World → World → Property → Prop

/--
  β-conversion.

  In Zalta's theory, `[λx φ]y ↔ φ[y/x]` for every condition φ without
  encoding subformulas.  Relative to an index: x exemplifies `[λ φ]` at
  v exactly when φ holds at v with x as the value of its variables.
-/
axiom beta_lam :
  ∀ (v x : World) (φ : Spec.Cond Property Propn),
    Exemplifies v x (lam φ) ↔ φ.eval Exemplifies Concrete Obtains v (fun _ => x)

/-- Truth of a condition at an index under an assignment. -/
abbrev Holds (φ : Spec.Cond Property Propn) (v : World) (g : Nat → World) : Prop :=
  φ.eval Exemplifies Concrete Obtains v g

/--
  β-conversion for vacuous properties, an instance of `beta_lam`.

  `VAC p` is the property `[λy p]`.  In Zalta's theory β-conversion
  gives `[λy p]x ↔ p`: an object exemplifies the property of being such
  that p exactly when p.  Relative to an index: x exemplifies `VAC p`
  at v exactly when p obtains at v.  It was formerly postulated.
-/
theorem beta_VAC (v x : World) (p : Propn) :
    Exemplifies v x (VAC p) ↔ Obtains v p :=
  beta_lam v x (.obt p)

/-- Obtaining at an index is exemplification of the vacuous property,
    by any object whatever. -/
theorem obtains_iff_exemplifies (v x : World) (p : Propn) :
    Obtains v p ↔ Exemplifies v x (VAC p) :=
  (beta_VAC v x p).symm

/-- Exemplification of a vacuous property does not depend on the
    object. -/
theorem exemplifies_VAC_indep (v x y : World) (p : Propn) :
    Exemplifies v x (VAC p) ↔ Exemplifies v y (VAC p) :=
  (beta_VAC v x p).trans (beta_VAC v y p).symm

/--
  Equal vacuous properties have the same obtaining conditions.

  As in Zalta's theory, this follows from β-conversion: if
  `[λy p] = [λy q]`, then p obtains at v iff anything exemplifies
  `[λy p]` at v, iff it exemplifies `[λy q]` at v, iff q obtains at v.
  It is weaker than injectivity of `VAC` and is compatible with
  necessarily equivalent but distinct propositions.  It was formerly
  postulated.
-/
theorem VAC_congr :
    ∀ (p q : Propn), VAC p = VAC q →
      ∀ v : World, Obtains v p ↔ Obtains v q :=
  fun p q h v => (beta_VAC v v p).symm.trans (h ▸ beta_VAC v v q)

/-- Truth in an object is encoding of the corresponding vacuous
    property. -/
theorem TrueIn_iff_Enc (x : World) (hx : Object x) (p : Propn) :
    (x ⊨ p) ↔ Enc x (VAC p) := by
  rw [TrueIn_def x p hx, Encp_def x p hx]
  exact ⟨fun ⟨F, hF, he⟩ => hF ▸ he, fun he => ⟨VAC p, rfl, he⟩⟩
