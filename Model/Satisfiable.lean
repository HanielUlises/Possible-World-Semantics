import Spec.Theory

/-
  A MODEL OF THE AXIOMS

  This file builds a concrete structure in which every axiom of the
  development holds, and in which the theory is not degenerate: there
  are two distinct worlds, a contingent proposition, a partial
  situation strictly below a world, an impossible situation, and an
  ordinary object alongside abstract ones, and an object that could
  have been concrete without actually being so.  Propositions are
  hyperintensional: there are distinct but necessarily equivalent
  propositions, and a situation that makes one true but not the other.

  The file imports nothing from the development, only the structure
  `Spec.Theory` that bundles its primitives and axioms.  Each primitive
  is given a concrete definition under its original name, and each
  axiom is proved as a theorem.  `theory` assembles them into a
  `Spec.Theory`, so Lean checks that every theorem here has exactly
  the statement of the corresponding axiom; and the development's own
  instance, `developmentTheory`, checks that every axiom has exactly
  the statement of its field.  The `rfl` lemmas in `Model.Spec` show
  that the definitions used here coincide with those of `Spec.Theory`,
  so the results about the model mean what they say in the
  development.

  Since every axiom is true in this structure, no contradiction is
  derivable from them: the axiom set is consistent relative to Lean's
  own logic.  `#print axioms Model.theory` lists only Lean's own
  axioms.

  The structure:
  * `Val := Bool` indexes two valuations; `true` is the actual one.
  * A proposition is a set of valuations together with a tag bit.
    The connectives are Boolean operations on the sets and join the
    tags, so the propositional identities hold; obtaining ignores the
    tag, so propositions that differ only in their tag are distinct but
    necessarily equivalent (`hyperintensional`).
  * Properties follow Aczel's models of object theory.  A property is an
    extension, a set of pairs of a valuation and a urelement, with an
    intensional tag; exemplification looks only at the valuation of the
    index and at the urelement of the object, which for an abstract
    object is a common proxy.  `lam φ` is the extension of φ, and the
    vacuous property `VAC p` is `lam (obt p)`, tagged with p.  Since
    conditions without encoding cannot tell apart objects with the same
    proxy (`eval_iff_evalU`), β-conversion holds for every condition,
    second-order ones included (`beta_lam`).
  * Objects are either modal indices `idx v`, which encode nothing
    (the ordinary objects), or abstract objects `abs S`, one for each
    set S of properties; the situations are those whose properties are
    all vacuous.  Abstract objects are
    concrete nowhere.  At the actual index only `idx true` is
    concrete; at the non-actual index both indices are, so the domain
    of concrete objects grows (`growing_domain`).
  * Situated truth is encoding, so `abs S ⊨ p` iff `p ∈ S`: partial
    in general.  Obtaining is evaluation at the index's valuation,
    with abstract objects evaluated at the actual valuation.
  * The actual index is `idx true`.  The actual world is defined, as in
    the development, by comprehension; it is the abstract object that
    encodes what holds at the actual valuation (`actualWorld_eq`).
-/

namespace Model

/-! ## Primitive types -/

/-- Valuations.  `true` is the actual valuation. -/
abbrev Val := Bool

/-- A proposition is a set of valuations together with a tag.  The
    tag plays no role in obtaining, so propositions that differ only
    in their tag are necessarily equivalent but distinct. -/
structure Propn where
  holds : Val → Prop
  tag   : Bool

/-- Propositions with the same valuations and the same tag are equal. -/
theorem Propn.ext' {p q : Propn} (h₁ : p.holds = q.holds) (h₂ : p.tag = q.tag) :
    p = q := by
  cases p; cases q; cases h₁; cases h₂; rfl

/-- Urelements: what exemplification sees of an object.  The two
    indices are their own urelements; every abstract object has the
    single proxy `star`. -/
inductive U where
  | ord  : Val → U
  | star : U

/-- Concreteness of urelements at a valuation: both indices are concrete
    at the non-actual valuation, only `ord true` at the actual one, and
    `star` never. -/
def ConcU (b : Val) : U → Prop
  | .ord c => b = false ∨ c = true
  | .star  => False

/-- Properties, after Aczel: an extension, a set of pairs of a valuation
    and a urelement, together with an intensional tag.  The tag of a
    vacuous property `VAC p` is p, so that `VAC` is injective and
    propositions stay hyperintensional in situations. -/
structure Property where
  ext : Val → U → Prop
  tag : Option Propn

/-- Truth of a condition at a valuation, under an assignment of
    urelements to variables.  The property quantifier ranges over the
    fixed type `Property`, so the definition is by structural recursion
    on the condition, impredicativity notwithstanding. -/
def evalU : Spec.Cond Property Propn → Val → (Nat → U) → Prop
  | .ex i F,   b, g => F.ext b (g i)
  | .conc i,   b, g => ConcU b (g i)
  | .obt p,    b, _ => p.holds b
  | .neg φ,    b, g => ¬ evalU φ b g
  | .conj φ ψ, b, g => evalU φ b g ∧ evalU ψ b g
  | .all i φ,  b, g => ∀ u : U, evalU φ b (Spec.update g i u)
  | .allP k,   b, g => ∀ F : Property, evalU (k F) b g
  | .box φ,    _, g => ∀ c : Val, evalU φ c g

/-- The tag of an abstract: the proposition, for a vacuous one. -/
def tagOf : Spec.Cond Property Propn → Option Propn
  | .obt p => some p
  | _      => none

/-- λ-abstraction: the extension of `[λ φ]` is the set of pairs at which
    φ holds with the urelement as the value of its variables. -/
def lam (φ : Spec.Cond Property Propn) : Property :=
  ⟨fun b u => evalU φ b (fun _ => u), tagOf φ⟩

/-- Objects: modal indices (ordinary) and abstract objects, one per
    set of properties. -/
inductive World where
  | idx : Val → World
  | abs : (Property → Prop) → World

open World

/-! ## Primitive relations and operators -/

/-- The vacuous property `[λy p]`. -/
def VAC (p : Propn) : Property := lam (.obt p)

theorem VAC_inj {p q : Propn} (h : VAC p = VAC q) : p = q :=
  Option.some.inj (congrArg Property.tag h)

def Enc : World → Property → Prop
  | idx _, _ => False
  | abs S, F => S F

def Encp (x : World) (p : Propn) : Prop := Enc x (VAC p)

def TrueIn (x : World) (p : Propn) : Prop := Encp x p

notation:30 x " ⊨ " p => TrueIn x p

def neg (p : Propn) : Propn := ⟨fun v => ¬ p.holds v, p.tag⟩

def conj (p q : Propn) : Propn := ⟨fun v => p.holds v ∧ q.holds v, p.tag || q.tag⟩

def disj (p q : Propn) : Propn := ⟨fun v => p.holds v ∨ q.holds v, p.tag || q.tag⟩

def impl (p q : Propn) : Propn := disj (neg p) q

def bic (p q : Propn) : Propn := conj (impl p q) (impl q p)

notation "¬ₚ" => neg
infixl:70 " ∧ₚ " => conj
infixl:65 " ∨ₚ " => disj
infixr:60 " →ₚ " => impl

def Obtains : World → Propn → Prop
  | idx v, p => p.holds v
  | abs _, p => p.holds true

def Concrete (w : World) : World → Prop
  | idx b => w = idx false ∨ b = true
  | abs _ => False

/-- The urelement of an object: an index is its own, and every abstract
    object has the proxy `star`. -/
def proxy : World → U
  | idx b => .ord b
  | abs _ => .star

/-- The valuation of an index: abstract objects, as indices, behave like
    the actual one. -/
def valOf : World → Val
  | idx b => b
  | abs _ => true

/-- Exemplification at an index: x exemplifies F at v when the pair of
    the valuation of v and the proxy of x is in the extension of F. -/
def Exemplifies (v x : World) (F : Property) : Prop := F.ext (valOf v) (proxy x)

def actualIndex : World := idx true


/-! ## Defined notions, as in the development and in `Spec.Theory` -/

def R (_ _ : World) : Prop := True

def Box (p : World → Prop) (w : World) : Prop :=
  ∀ v : World, R w v → p v

def Diamond (p : World → Prop) : World → Prop :=
  fun w => ¬ Box (fun v => ¬ p v) w

notation "□" => Box
notation "◊" => Diamond

def OrdinaryObject (x : World) : Prop :=
  ◊ (fun w => Concrete w x) x

def AbstractObject (x : World) : Prop :=
  ¬ ◊ (fun w => Concrete w x) x

notation "O!" => OrdinaryObject
notation "A!" => AbstractObject

def Object (x : World) : Prop :=
  O! x ∨ A! x

def Situation (x : World) : Prop :=
  A! x ∧ ∀ F : Property, Enc x F → ∃ p : Propn, F = VAC p

def PartOf (x y : World) : Prop :=
  ∀ F : Property, Enc x F → Enc y F

notation:15 x " ⊴ " y => PartOf x y

def Agree (s s' : World) : Prop :=
  ∀ p : Propn, (s ⊨ p) ↔ (s' ⊨ p)

def ExtEq (s s' : World) : Prop :=
  Situation s ∧ Situation s' ∧ Agree s s'

def Actual (s : World) : Prop :=
  ∀ p : Propn, (s ⊨ p) → Obtains actualIndex p

def Possible (s : World) : Prop :=
  ◊ (fun v => ∀ p : Propn, (s ⊨ p) → Obtains v p) actualIndex

def Worldhood (s : World) : Prop :=
  Situation s ∧
  ◊ (fun v => ∀ p : Propn, (s ⊨ p) ↔ Obtains v p) actualIndex

def Maximal₁ (s : World) : Prop :=
  ∀ p : Propn, (s ⊨ p) ∨ (s ⊨ ¬ₚ p)

def Partial₁ (s : World) : Prop :=
  ∃ p : Propn, ¬ (s ⊨ p) ∧ ¬ (s ⊨ ¬ₚ p)

def Consistent (s : World) : Prop :=
  ¬ ∃ p : Propn, (s ⊨ p) ∧ (s ⊨ ¬ₚ p)

def Actually (p : World → Prop) : World → Prop :=
  fun _ => p actualIndex

notation "𝒜" => Actually

def AllConcrete (φ : World → World → Prop) : World → Prop :=
  fun v => ∀ x : World, Concrete v x → φ x v

def EverythingActuallyConcrete : World → Prop :=
  AllConcrete (fun x => 𝒜 (fun v => Concrete v x))

def Barcan (φ : World → World → Prop) : World → Prop :=
  fun w => (∀ x : World, Concrete w x → □ (φ x) w) → □ (AllConcrete φ) w

def ConverseBarcan (φ : World → World → Prop) : World → Prop :=
  fun w => □ (AllConcrete φ) w → ∀ x : World, Concrete w x → □ (φ x) w

/-! ## Helper lemmas -/

theorem diamond_intro {p : World → Prop} {w : World} (v : World)
    (h : p v) : ◊ p w :=
  fun hbox => hbox v trivial h

theorem diamond_elim {p : World → Prop} {w : World}
    (h : ◊ p w) : ∃ v, p v :=
  Classical.byContradiction fun hne => h (fun v _ hpv => hne ⟨v, hpv⟩)

theorem idx_ordinary (b : Val) : O! (idx b) :=
  diamond_intro (idx false) (Or.inl rfl)

theorem abs_abstract (S : Property → Prop) : A! (abs S) :=
  fun h => h (fun _ _ hc => hc)

theorem not_abstract_idx (b : Val) : ¬ A! (idx b) :=
  fun h => h (idx_ordinary b)

theorem abs_situation (S : Property → Prop) (hS : ∀ F, S F → ∃ p, F = VAC p) :
    Situation (abs S) :=
  ⟨abs_abstract S, hS⟩

/-- The vacuous properties of the propositions satisfying P. -/
def vacOf (P : Propn → Prop) : Property → Prop :=
  fun F => ∃ p : Propn, F = VAC p ∧ P p

theorem vacOf_situation (P : Propn → Prop) : Situation (abs (vacOf P)) :=
  abs_situation _ fun _ ⟨p, hp, _⟩ => ⟨p, hp⟩

theorem TrueIn_vacOf (P : Propn → Prop) (p : Propn) : (abs (vacOf P) ⊨ p) ↔ P p :=
  ⟨fun ⟨_, hq, hP⟩ => by rw [VAC_inj hq]; exact hP, fun h => ⟨p, rfl, h⟩⟩

theorem concrete_iff (w x : World) : Concrete w x ↔ ConcU (valOf w) (proxy x) := by
  cases x with
  | abs _ => exact Iff.rfl
  | idx c =>
    cases w with
    | idx b =>
      show (idx b = idx false ∨ c = true) ↔ (b = false ∨ c = true)
      exact ⟨fun h => h.imp_left World.idx.inj, fun h => h.imp_left (congrArg idx)⟩
    | abs _ =>
      show (abs _ = idx false ∨ c = true) ↔ (true = false ∨ c = true)
      exact ⟨fun h => h.imp_left (fun h' => World.noConfusion h'),
             fun h => h.imp_left (fun h' => Bool.noConfusion h')⟩

theorem obtains_iff (v : World) (p : Propn) : Obtains v p ↔ p.holds (valOf v) := by
  cases v <;> exact Iff.rfl

theorem proxy_update (g : Nat → World) (i : Nat) (d : World) :
    (fun j => proxy (Spec.update g i d j)) = Spec.update (fun j => proxy (g j)) i (proxy d) := by
  funext j
  unfold Spec.update
  split <;> rfl

theorem proxy_surjective (u : U) : ∃ x : World, proxy x = u := by
  cases u with
  | ord b => exact ⟨idx b, rfl⟩
  | star => exact ⟨abs (fun _ => False), rfl⟩

/-- Conditions without encoding cannot tell apart objects with the same
    proxy, nor indices with the same valuation: the truth of a condition
    is its truth at the valuation of the index, under the proxies of the
    values of its variables.  This is why every condition defines a
    property, second-order ones included. -/
theorem eval_iff_evalU (φ : Spec.Cond Property Propn) :
    ∀ (v : World) (g : Nat → World),
      φ.eval Exemplifies Concrete Obtains v g ↔ evalU φ (valOf v) (fun j => proxy (g j)) := by
  induction φ with
  | ex i F => intro v g; exact Iff.rfl
  | conc i => intro v g; exact concrete_iff v (g i)
  | obt p => intro v g; exact obtains_iff v p
  | neg φ ih => intro v g; exact not_congr (ih v g)
  | conj φ ψ ihφ ihψ => intro v g; exact and_congr (ihφ v g) (ihψ v g)
  | all i φ ih =>
    intro v g
    show (∀ d : World, _) ↔ ∀ u : U, _
    constructor
    · intro h u
      obtain ⟨d, rfl⟩ := proxy_surjective u
      have := (ih v (Spec.update g i d)).mp (h d)
      rwa [proxy_update] at this
    · intro h d
      have := h (proxy d)
      rw [← proxy_update] at this
      exact (ih v _).mpr this
  | allP k ih => intro v g; exact forall_congr' fun F => ih F v g
  | box φ ih =>
    intro v g
    show (∀ u : World, _) ↔ ∀ c : Val, _
    constructor
    · intro h c
      exact (ih (idx c) g).mp (h (idx c))
    · intro h u
      exact (ih u g).mpr (h (valOf u))

/-! ## The axioms, proved -/

theorem bic_def :
  ∀ p q : Propn, bic p q = conj (impl p q) (impl q p) :=
  fun _ _ => rfl

theorem neg_neg :
  ∀ p : Propn, neg (neg p) = p :=
  fun _ => Propn.ext' (funext fun _ => propext
    ⟨fun h => Classical.byContradiction h, fun h hn => hn h⟩) rfl

theorem deMorgan_conj :
  ∀ p q : Propn, neg (conj p q) = disj (neg p) (neg q) :=
  fun p _ => Propn.ext' (funext fun v => propext
    ⟨fun h => (Classical.em (p.holds v)).elim
        (fun hp => Or.inr fun hq => h ⟨hp, hq⟩) Or.inl,
     fun h ⟨hp, hq⟩ => h.elim (· hp) (· hq)⟩) rfl

theorem deMorgan_disj :
  ∀ p q : Propn, neg (disj p q) = conj (neg p) (neg q) :=
  fun _ _ => Propn.ext' (funext fun _ => propext
    ⟨fun h => ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩,
     fun ⟨hnp, hnq⟩ h => h.elim hnp hnq⟩) rfl

theorem impl_as_disj :
  ∀ p q : Propn, impl p q = disj (neg p) q :=
  fun _ _ => rfl

theorem conj_comm :
  ∀ p q : Propn, conj p q = conj q p :=
  fun _ _ => Propn.ext' (funext fun _ => propext and_comm) (Bool.or_comm _ _)

theorem disj_comm :
  ∀ p q : Propn, disj p q = disj q p :=
  fun _ _ => Propn.ext' (funext fun _ => propext or_comm) (Bool.or_comm _ _)

theorem conj_assoc :
  ∀ p q r : Propn, conj (conj p q) r = conj p (conj q r) :=
  fun _ _ _ => Propn.ext' (funext fun _ => propext and_assoc) (Bool.or_assoc _ _ _)

theorem disj_assoc :
  ∀ p q r : Propn, disj (disj p q) r = disj p (disj q r) :=
  fun _ _ _ => Propn.ext' (funext fun _ => propext or_assoc) (Bool.or_assoc _ _ _)

theorem Encp_def :
  ∀ x : World, ∀ p : Propn,
    Object x →
      (Encp x p ↔
        ∃ F : Property, F = VAC p ∧ Enc x F) :=
  fun _ p _ => ⟨fun h => ⟨VAC p, rfl, h⟩, fun ⟨_, hF, h⟩ => by subst hF; exact h⟩

theorem TrueIn_def :
  ∀ x : World, ∀ p : Propn,
    Object x →
      ((x ⊨ p) ↔ Encp x p) :=
  fun _ _ _ => Iff.rfl

theorem Obtains_neg :
  ∀ (v : World) (p : Propn),
    Obtains v (¬ₚ p) ↔ ¬ Obtains v p := by
  intro v p; cases v <;> exact Iff.rfl

theorem Obtains_conj :
  ∀ (v : World) (p q : Propn),
    Obtains v (p ∧ₚ q) ↔ Obtains v p ∧ Obtains v q := by
  intro v p q; cases v <;> exact Iff.rfl

theorem Obtains_disj :
  ∀ (v : World) (p q : Propn),
    Obtains v (p ∨ₚ q) ↔ Obtains v p ∨ Obtains v q := by
  intro v p q; cases v <;> exact Iff.rfl

theorem Obtains_impl :
  ∀ (v : World) (p q : Propn),
    Obtains v (p →ₚ q) ↔ (Obtains v p → Obtains v q) := by
  intro v p q
  cases v <;>
    exact ⟨fun h hp => h.elim (absurd hp) id,
      fun h => (Classical.em _).elim (fun hp => Or.inr (h hp)) Or.inl⟩

theorem beta_lam :
  ∀ (v x : World) (φ : Spec.Cond Property Propn),
    Exemplifies v x (lam φ) ↔ φ.eval Exemplifies Concrete Obtains v (fun _ => x) :=
  fun v x φ => (eval_iff_evalU φ v (fun _ => x)).symm

/-- β-conversion for vacuous properties, an instance of `beta_lam`. -/
theorem beta_VAC (v x : World) (p : Propn) : Exemplifies v x (VAC p) ↔ Obtains v p :=
  beta_lam v x (.obt p)

theorem ordinary_no_encoding :
  ∀ x : World, O! x → □ (fun _ => ¬ ∃ F : Property, Enc x F) x := by
  intro x hx
  cases x with
  | idx _ => exact fun _ _ ⟨_, h⟩ => h
  | abs S => exact absurd hx (abs_abstract S)

theorem Comprehension :
  ∀ φ : Property → Prop,
    ∃ x : World,
      A! x ∧ ∀ F : Property, Enc x F ↔ φ F :=
  fun φ => ⟨abs φ, abs_abstract φ, fun _ => Iff.rfl⟩

noncomputable def actualWorld : World :=
  Classical.choose (Comprehension (fun F => ∃ p : Propn, F = VAC p ∧ Obtains actualIndex p))

theorem abstract_extensionality :
  ∀ x y : World,
    A! x → A! y → (∀ F : Property, Enc x F ↔ Enc y F) → x = y := by
  intro x y hx hy h
  cases x with
  | idx b => exact absurd hx (not_abstract_idx b)
  | abs S =>
    cases y with
    | idx b => exact absurd hy (not_abstract_idx b)
    | abs T => exact congrArg abs (funext fun F => propext (h F))

/-! ## The model as a theory -/

/-- The model, as an instance of `Spec.Theory`. -/
noncomputable def theory : Spec.Theory where
  World := World
  Property := Property
  Propn := Propn
  Enc := Enc
  Encp := Encp
  lam := lam
  Concrete := Concrete
  neg := neg
  conj := conj
  disj := disj
  impl := impl
  bic := bic
  bic_def := bic_def
  neg_neg := neg_neg
  deMorgan_conj := deMorgan_conj
  deMorgan_disj := deMorgan_disj
  impl_as_disj := impl_as_disj
  conj_comm := conj_comm
  disj_comm := disj_comm
  conj_assoc := conj_assoc
  disj_assoc := disj_assoc
  TrueIn := TrueIn
  Encp_def := Encp_def
  TrueIn_def := TrueIn_def
  Obtains := Obtains
  Obtains_neg := Obtains_neg
  Obtains_conj := Obtains_conj
  Obtains_disj := Obtains_disj
  Obtains_impl := Obtains_impl
  Exemplifies := Exemplifies
  beta_lam := beta_lam
  ordinary_no_encoding := ordinary_no_encoding
  Comprehension := Comprehension
  abstract_extensionality := abstract_extensionality
  actualIndex := actualIndex

/-- The axioms have a model. -/
theorem consistent : Nonempty Spec.Theory := ⟨theory⟩

/-! ## The definitions used here are those of `Spec.Theory` -/

namespace Spec

theorem R_eq : (R : World → World → Prop) = _root_.Spec.R := rfl
theorem Box_eq : (Box : (World → Prop) → World → Prop) = _root_.Spec.Box := rfl
theorem Diamond_eq : (Diamond : (World → Prop) → World → Prop) = _root_.Spec.Diamond := rfl
theorem OrdinaryObject_eq : OrdinaryObject = _root_.Spec.OrdinaryObject Concrete := rfl
theorem AbstractObject_eq : AbstractObject = _root_.Spec.AbstractObject Concrete := rfl
theorem Object_eq : Object = _root_.Spec.Object Concrete := rfl
theorem VAC_eq : VAC = theory.VAC := rfl
theorem Situation_eq : Situation = theory.Situation := rfl
theorem PartOf_eq : PartOf = theory.PartOf := rfl
theorem Agree_eq : Agree = theory.Agree := rfl
theorem ExtEq_eq : ExtEq = theory.ExtEq := rfl
theorem actualWorld_eq' : actualWorld = theory.actualWorld := rfl
theorem Actual_eq : Actual = theory.Actual := rfl
theorem Possible_eq : Possible = theory.Possible := rfl
theorem Worldhood_eq : Worldhood = theory.Worldhood := rfl
theorem Maximal₁_eq : Maximal₁ = theory.Maximal₁ := rfl
theorem Partial₁_eq : Partial₁ = theory.Partial₁ := rfl
theorem Consistent_eq : Consistent = theory.Consistent := rfl
theorem Actually_eq : Actually = theory.Actually := rfl
theorem AllConcrete_eq : AllConcrete = theory.AllConcrete := rfl
theorem EverythingActuallyConcrete_eq :
    EverythingActuallyConcrete = theory.EverythingActuallyConcrete := rfl
theorem Barcan_eq : Barcan = theory.Barcan := rfl
theorem ConverseBarcan_eq : ConverseBarcan = theory.ConverseBarcan := rfl

end Spec

/-! ## Non-degeneracy

  The model refutes each collapse found in earlier versions of the
  axioms: there is more than one world, there are propositions and
  some are contingent, situations can be partial and strictly smaller
  than worlds, possibility is a real constraint, and ordinary and
  abstract objects coexist.
-/

/-- The actual world is the abstract object encoding what holds at the
    actual valuation. -/
theorem actualWorld_eq : actualWorld = abs (vacOf fun p => p.holds true) := by
  have spec := Classical.choose_spec
    (Comprehension (fun F => ∃ p : Propn, F = VAC p ∧ Obtains actualIndex p))
  exact abstract_extensionality _ _ spec.1 (abs_abstract _) spec.2

/-- The world that makes true exactly what holds at the non-actual
    valuation. -/
def otherWorld : World := abs (vacOf fun p => p.holds false)

/-- A contingent proposition: true at the actual valuation only. -/
def contingentProp : Propn := ⟨fun b => b = true, false⟩

/-- The situation that makes nothing true. -/
def emptySituation : World := abs (fun _ => False)

/-- The situation that makes everything true. -/
def trivialSituation : World := abs (vacOf fun _ => True)

theorem actualWorld_is_world : Worldhood actualWorld := by
  rw [actualWorld_eq]
  exact ⟨vacOf_situation _, diamond_intro (idx true) fun p => TrueIn_vacOf _ p⟩

theorem otherWorld_is_world : Worldhood otherWorld :=
  ⟨vacOf_situation _, diamond_intro (idx false) fun p => TrueIn_vacOf _ p⟩

theorem worlds_distinct : actualWorld ≠ otherWorld := by
  rw [actualWorld_eq]
  intro h
  have h1 : abs (vacOf fun p => p.holds true) ⊨ contingentProp :=
    (TrueIn_vacOf _ _).mpr rfl
  rw [h] at h1
  exact Bool.false_ne_true ((TrueIn_vacOf (fun p => p.holds false) contingentProp).mp h1)

theorem contingent :
    ◊ (fun v => Obtains v contingentProp) actualIndex ∧
    ◊ (fun v => Obtains v (¬ₚ contingentProp)) actualIndex :=
  ⟨diamond_intro (idx true) rfl,
   diamond_intro (idx false) (fun h => Bool.noConfusion h)⟩

theorem emptySituation_partial : Partial₁ emptySituation :=
  ⟨contingentProp, id, id⟩

theorem emptySituation_strict_part :
    (emptySituation ⊴ actualWorld) ∧ emptySituation ≠ actualWorld := by
  rw [actualWorld_eq]
  refine ⟨fun _ h => h.elim, fun h => ?_⟩
  have h1 : abs (vacOf fun p => p.holds true) ⊨ contingentProp :=
    (TrueIn_vacOf _ _).mpr rfl
  rw [← h] at h1
  exact h1

theorem emptySituation_possible : Possible emptySituation :=
  diamond_intro (idx true) fun _ h => h.elim

theorem emptySituation_not_world : ¬ Worldhood emptySituation := by
  intro ⟨_, h⟩
  obtain ⟨v, hv⟩ := diamond_elim h
  cases v with
  | idx b =>
    cases b with
    | true  => exact (hv contingentProp).mpr rfl
    | false => exact (hv (¬ₚ contingentProp)).mpr (fun h => Bool.noConfusion h)
  | abs _ => exact (hv contingentProp).mpr rfl

theorem trivialSituation_impossible : ¬ Possible trivialSituation := by
  intro h
  obtain ⟨v, hv⟩ := diamond_elim h
  exact (Obtains_neg v contingentProp).mp
    (hv (¬ₚ contingentProp) ⟨_, rfl, trivial⟩) (hv contingentProp ⟨_, rfl, trivial⟩)

theorem ordinary_and_abstract_exist :
    O! (idx true) ∧ A! actualWorld :=
  ⟨idx_ordinary true, actualWorld_eq ▸ abs_abstract _⟩

/-- A contingent logical truth in a model of the whole theory: the
    actuality truth for `contingentProp` holds at the actual world, as
    it does for every proposition, but its necessitation fails, since
    at the non-actual index the proposition does not obtain while it
    actually does. -/
theorem contingent_logical_truth :
    (fun w => Obtains w contingentProp ↔
      𝒜 (fun v => Obtains v contingentProp) w) actualIndex ∧
    ¬ □ (fun w => Obtains w contingentProp ↔
      𝒜 (fun v => Obtains v contingentProp) w) actualIndex :=
  ⟨Iff.rfl, fun h => Bool.noConfusion ((h (idx false) trivial).mpr rfl)⟩

/-- The domain of concrete objects varies: `idx false` is concrete at
    the non-actual index but not at the actual one. -/
theorem growing_domain :
    Concrete (idx false) (idx false) ∧ ¬ Concrete actualIndex (idx false) :=
  ⟨Or.inl rfl, fun h => h.elim (fun h' => Bool.noConfusion (World.idx.inj h'))
    (fun h' => Bool.noConfusion h')⟩

/-- A quantified contingent logical truth in a model of the whole
    theory: everything concrete is actually concrete at the actual
    index, as it is in every model, but not necessarily, since
    `idx false` could have been concrete without actually being so. -/
theorem quantified_contingent_logical_truth :
    EverythingActuallyConcrete actualIndex ∧
    ¬ □ EverythingActuallyConcrete actualIndex :=
  ⟨fun _ h => h,
   fun h => growing_domain.2 (h (idx false) trivial (idx false) growing_domain.1)⟩

/-- The Barcan formula fails at the actual index: everything actually
    concrete is necessarily actually concrete, but `idx false` could
    be concrete without being actually concrete. -/
theorem barcan_fails :
    ¬ Barcan (fun x _ => Concrete actualIndex x) actualIndex :=
  fun h => growing_domain.2
    (h (fun _ hx _ _ => hx) (idx false) trivial (idx false) growing_domain.1)

/-- The converse Barcan formula fails at the non-actual index: necessarily
    everything concrete is concrete, but `idx false`, concrete there, is
    not concrete at the actual index. -/
theorem converseBarcan_fails :
    ¬ ConverseBarcan (fun x v => Concrete v x) (idx false) :=
  fun h => growing_domain.2
    (h (fun _ _ _ hx => hx) (idx false) growing_domain.1 actualIndex trivial)

/-- A proposition necessarily equivalent to `contingentProp` but
    distinct from it. -/
def variantProp : Propn := ⟨fun b => b = true, true⟩

/-- The situation that makes `contingentProp` true and nothing else. -/
def singletonSituation : World := abs (vacOf fun p => p = contingentProp)

/-- Propositions are hyperintensional: `contingentProp` and
    `variantProp` are distinct but necessarily equivalent, and a
    possible situation makes the first true but not the second. -/
theorem hyperintensional :
    contingentProp ≠ variantProp ∧
    □ (fun v => Obtains v contingentProp ↔ Obtains v variantProp) actualIndex ∧
    Situation singletonSituation ∧ Possible singletonSituation ∧
    (singletonSituation ⊨ contingentProp) ∧ ¬ (singletonSituation ⊨ variantProp) :=
  ⟨fun h => Bool.noConfusion (congrArg Propn.tag h),
   fun v _ => by cases v <;> exact Iff.rfl,
   vacOf_situation _,
   diamond_intro (idx true) fun p h => by
     obtain ⟨q, hq, rfl⟩ := h
     rw [VAC_inj hq]
     rfl,
   ⟨_, rfl, rfl⟩,
   fun ⟨_, hq, h⟩ => Bool.noConfusion (congrArg Propn.tag ((VAC_inj hq).trans h))⟩

/-- Encoding and exemplification come apart in both directions.  The
    empty situation exemplifies `VAC contingentProp` at the actual index,
    since `contingentProp` obtains there, but does not encode it; the
    trivial situation encodes `VAC (¬ₚ contingentProp)` but does not
    exemplify it there.  Hence truth in a situation, which is encoding,
    and obtaining, which is exemplification, differ. -/
theorem encoding_exemplification_differ :
    (Exemplifies actualIndex emptySituation (VAC contingentProp) ∧
      ¬ Enc emptySituation (VAC contingentProp)) ∧
    (Enc trivialSituation (VAC (¬ₚ contingentProp)) ∧
      ¬ Exemplifies actualIndex trivialSituation (VAC (¬ₚ contingentProp))) :=
  ⟨⟨(beta_VAC _ _ _).mpr rfl, id⟩,
   ⟨⟨_, rfl, trivial⟩, fun h => (beta_VAC _ _ _).mp h rfl⟩⟩

/-- The property of being concrete, `[λx E!x]`. -/
def concreteness : Property := lam (.conc 0)

/-- Properties are not propositions.  Whether an object exemplifies a
    vacuous property does not depend on the object, but at the actual
    index `idx true` exemplifies concreteness and the empty situation
    does not; so concreteness is not `VAC p` for any p. -/
theorem nonvacuous_property :
    (Exemplifies actualIndex (idx true) concreteness ∧
      ¬ Exemplifies actualIndex emptySituation concreteness) ∧
    ∀ p : Propn, concreteness ≠ VAC p :=
  ⟨⟨(beta_lam _ _ _).mpr (Or.inr rfl), fun h => (beta_lam _ _ _).mp h⟩,
   fun p h => by
     have e1 : Exemplifies actualIndex (idx true) concreteness :=
       (beta_lam _ _ _).mpr (Or.inr rfl)
     have e2 : ¬ Exemplifies actualIndex emptySituation concreteness :=
       fun h' => (beta_lam _ _ _).mp h'
     rw [h] at e1 e2
     exact e2 ((beta_VAC _ _ _).mpr ((beta_VAC _ _ _).mp e1))⟩

/-- Identity of indiscernibles fails for exemplification.  The empty and
    the trivial situation are distinct, but they exemplify the same
    properties at every index, since they have the same proxy; they are
    told apart only by what they encode. -/
theorem indiscernible_abstracta :
    emptySituation ≠ trivialSituation ∧
    ∀ (v : World) (F : Property),
      Exemplifies v emptySituation F ↔ Exemplifies v trivialSituation F := by
  refine ⟨fun h => ?_, fun _ _ => Iff.rfl⟩
  have ht : trivialSituation ⊨ contingentProp := ⟨_, rfl, trivial⟩
  rw [← h] at ht
  exact ht

/-- In the model, nothing has all its properties necessarily, since
    `contingentProp` is contingent. -/
theorem no_superessential (w x : World) :
    ¬ Exemplifies w x (lam theory.superessential) :=
  theory.no_superessential contingentProp (idx true) (idx false) rfl
    (fun h => Bool.noConfusion h) w x

/-- A necessary proposition: it holds at every valuation. -/
def necessaryProp : Propn := ⟨fun _ => True, false⟩

/-- The situation that makes `necessaryProp` true and nothing else. -/
def necessarySituation : World := abs (vacOf fun p => p = necessaryProp)

/-- Ontological dependence, as in Grounding/Dependence.lean. -/
def OntologicallyDepends (s s' : World) : Prop :=
  ∀ u : World, Situation u → (s ⊴ u) → (s' ⊴ u)

/-- Obtaining at an index, as in Grounding/Dependence.lean. -/
def ObtainsAt (s v : World) : Prop :=
  ∀ p : Propn, (s ⊨ p) → Obtains v p

/-- Modal dependence does not imply ontological dependence, as Fine
    argues against the modal analysis of dependence.  Necessarily, if
    the empty situation obtains, so does `necessarySituation`, since
    what it makes true obtains at every index; but the empty situation
    does not depend on it, since it is not one of its parts.  The
    converse holds in every model (`depends_box_obtains`). -/
theorem modal_dependence_not_dependence :
    □ (fun v => ObtainsAt emptySituation v → ObtainsAt necessarySituation v)
      actualIndex ∧
    ¬ OntologicallyDepends emptySituation necessarySituation :=
  ⟨fun v _ _ p hp => by
     obtain ⟨q, hq, rfl⟩ := hp
     rw [VAC_inj hq]
     cases v <;> exact True.intro,
   fun h => h emptySituation (abs_situation _ fun _ h => h.elim) (fun _ h => h)
     (VAC necessaryProp) ⟨_, rfl, rfl⟩⟩

/-- The model is non-degenerate. -/
theorem nondegenerate :
    (Worldhood actualWorld ∧ Worldhood otherWorld ∧ actualWorld ≠ otherWorld) ∧
    (Partial₁ emptySituation ∧ (emptySituation ⊴ actualWorld) ∧
      emptySituation ≠ actualWorld) ∧
    (Possible emptySituation ∧ ¬ Worldhood emptySituation) ∧
    ¬ Possible trivialSituation ∧
    (◊ (fun v => Obtains v contingentProp) actualIndex ∧
      ◊ (fun v => Obtains v (¬ₚ contingentProp)) actualIndex) ∧
    (O! (idx true) ∧ A! actualWorld) :=
  ⟨⟨actualWorld_is_world, otherWorld_is_world, worlds_distinct⟩,
   ⟨emptySituation_partial, emptySituation_strict_part.1,
     emptySituation_strict_part.2⟩,
   ⟨emptySituation_possible, emptySituation_not_world⟩,
   trivialSituation_impossible,
   contingent,
   ordinary_and_abstract_exist⟩

end Model
