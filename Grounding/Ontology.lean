import Spec.Cond

/-
  ontological primitives.

  this file introduces the basic entities of the theory.
  all notions are taken as primitive and governed by axioms,
  in the spirit of higher-order modal and situation semantics.
-/

/--
  the domain of objects.

  worlds and situations are not distinguished at the type level.
-/
axiom World : Type

/--
  the domain of properties.

  properties are intensional entities which may be encoded.
-/
axiom Property : Type

/--
  the domain of propositions.

  propositions are intensional and evaluated relative to situations.
-/
axiom Propn : Type

/--
  encoding relation between objects and properties.
-/
axiom Enc : World → Property → Prop

/--
  encoding relation between objects and propositions.
-/
axiom Encp : World → Propn → Prop

/--
  λ-abstraction.

  `lam φ` is the property `[λx φ]`, abstracted from a condition φ
  without encoding subformulas (Spec/Cond.lean).  Its exemplification
  conditions are given by β-conversion (`beta_lam`, Grounding/Truth.lean).
-/
axiom lam : Spec.Cond Property Propn → Property

/--
  vacuous abstraction: the property `[λy p]` of being such that p,
  abstracted from the condition that p obtains.
-/
noncomputable def VAC (p : Propn) : Property := lam (.obt p)
