/-
  FRAME CORRESPONDENCE

  `Modality/Frames.lean` takes the accessibility relation to be
  universal.  This file justifies that choice.  For an arbitrary
  relation R on an arbitrary type W, necessity and possibility are
  defined as in `Modality/Operators.lean`, and a schema is valid on the
  frame ⟨W, R⟩ when it holds at every world under every valuation.  The
  main results:

  * K is valid on every frame;
  * D, T, 4, B and 5 are valid on a frame exactly when R is serial,
    reflexive, transitive, symmetric and euclidean, respectively;
  * T and 5 are together valid exactly when R is an equivalence
    relation, and so are T, 4 and B;
  * the S5 schemas do not force R to be universal (`twoCells`), but
    under an equivalence relation, necessity at a world is truth
    throughout its equivalence class, on which R is universal.

  The last point is the one that matters: S5 cannot tell an
  equivalence relation from the universal relation on a single class.
  `ActualityLogic` makes this precise for the language with 𝒜.

  Nothing here depends on the axioms of the development; the file
  uses only Lean's own logic.
-/

namespace Correspondence

variable {W : Type}

/-- Necessity over the relation R: truth at every R-accessible world. -/
def box (R : W → W → Prop) (p : W → Prop) (w : W) : Prop :=
  ∀ v, R w v → p v

/-- Possibility over the relation R, as the dual of necessity. -/
def dia (R : W → W → Prop) (p : W → Prop) (w : W) : Prop :=
  ¬ box R (fun v => ¬ p v) w

/-- Possibility is witnessed by an accessible world. -/
theorem dia_iff_exists (R : W → W → Prop) (p : W → Prop) (w : W) :
    dia R p w ↔ ∃ v, R w v ∧ p v := by
  constructor
  · intro h
    exact Classical.byContradiction fun hne =>
      h (fun v hv hp => hne ⟨v, hv, hp⟩)
  · rintro ⟨v, hv, hp⟩ hbox
    exact hbox v hv hp

/-- A schema, given with its frame relation, is valid when it holds at
    every world under every valuation of its propositional variable. -/
def Valid (φ : (W → Prop) → W → Prop) : Prop :=
  ∀ p w, φ p w

/-! ## The schemas -/

/-- D: what is necessary is possible. -/
def schemaD (R : W → W → Prop) (p : W → Prop) (w : W) : Prop :=
  box R p w → dia R p w

/-- T: what is necessary is the case. -/
def schemaT (R : W → W → Prop) (p : W → Prop) (w : W) : Prop :=
  box R p w → p w

/-- 4: what is necessary is necessarily necessary. -/
def schema4 (R : W → W → Prop) (p : W → Prop) (w : W) : Prop :=
  box R p w → box R (box R p) w

/-- B: what is the case is necessarily possible. -/
def schemaB (R : W → W → Prop) (p : W → Prop) (w : W) : Prop :=
  p w → box R (dia R p) w

/-- 5: what is possible is necessarily possible. -/
def schema5 (R : W → W → Prop) (p : W → Prop) (w : W) : Prop :=
  dia R p w → box R (dia R p) w

/-! ## The frame conditions -/

def Serial (R : W → W → Prop) : Prop := ∀ w, ∃ v, R w v
def Reflexive (R : W → W → Prop) : Prop := ∀ w, R w w
def Transitive (R : W → W → Prop) : Prop := ∀ w u v, R w u → R u v → R w v
def Symmetric (R : W → W → Prop) : Prop := ∀ w v, R w v → R v w
def Euclidean (R : W → W → Prop) : Prop := ∀ w u v, R w u → R w v → R u v
def Universal (R : W → W → Prop) : Prop := ∀ w v, R w v

/-! ## Correspondence -/

/-- K holds on every frame. -/
theorem K_valid (R : W → W → Prop) (p q : W → Prop) (w : W) :
    box R (fun v => p v → q v) w → box R p w → box R q w :=
  fun hpq hp v hv => hpq v hv (hp v hv)

/-- D corresponds to seriality. -/
theorem D_iff_serial (R : W → W → Prop) :
    Valid (schemaD R) ↔ Serial R := by
  constructor
  · intro h w
    obtain ⟨v, hv, _⟩ :=
      (dia_iff_exists R _ w).mp (h (fun _ => True) w (fun _ _ => trivial))
    exact ⟨v, hv⟩
  · intro hS p w hbox
    obtain ⟨v, hv⟩ := hS w
    exact (dia_iff_exists R p w).mpr ⟨v, hv, hbox v hv⟩

/-- T corresponds to reflexivity. -/
theorem T_iff_reflexive (R : W → W → Prop) :
    Valid (schemaT R) ↔ Reflexive R :=
  ⟨fun h w => h (R w) w (fun _ hv => hv),
   fun hR _ w hbox => hbox w (hR w)⟩

/-- 4 corresponds to transitivity. -/
theorem four_iff_transitive (R : W → W → Prop) :
    Valid (schema4 R) ↔ Transitive R :=
  ⟨fun h w u v hwu huv => h (R w) w (fun _ hv => hv) u hwu v huv,
   fun hR _ w hbox u hwu v huv => hbox v (hR w u v hwu huv)⟩

/-- B corresponds to symmetry. -/
theorem B_iff_symmetric (R : W → W → Prop) :
    Valid (schemaB R) ↔ Symmetric R := by
  constructor
  · intro h w v hwv
    obtain ⟨u, hvu, rfl⟩ :=
      (dia_iff_exists R (· = w) v).mp (h (· = w) w rfl v hwv)
    exact hvu
  · intro hS p w hp v hwv
    exact (dia_iff_exists R p v).mpr ⟨w, hS w v hwv, hp⟩

/-- 5 corresponds to euclideanness. -/
theorem five_iff_euclidean (R : W → W → Prop) :
    Valid (schema5 R) ↔ Euclidean R := by
  constructor
  · intro h w u v hwu hwv
    have hdia : dia R (· = v) w := (dia_iff_exists R _ w).mpr ⟨v, hwv, rfl⟩
    obtain ⟨x, hux, rfl⟩ := (dia_iff_exists R (· = v) u).mp (h _ w hdia u hwu)
    exact hux
  · intro hE p w hdia u hwu
    obtain ⟨v, hwv, hp⟩ := (dia_iff_exists R p w).mp hdia
    exact (dia_iff_exists R p u).mpr ⟨v, hE w u v hwu hwv, hp⟩

/-! ## S5 frames -/

/-- A reflexive euclidean relation is an equivalence relation, and
    conversely. -/
theorem equivalence_iff_reflexive_euclidean (R : W → W → Prop) :
    Equivalence R ↔ Reflexive R ∧ Euclidean R := by
  constructor
  · intro hE
    exact ⟨hE.refl, fun _ _ _ hwu hwv => hE.trans (hE.symm hwu) hwv⟩
  · rintro ⟨hR, hEu⟩
    have hS : Symmetric R := fun w v hwv => hEu w v w hwv (hR w)
    exact ⟨hR, fun h => hS _ _ h, fun hwu huv => hEu _ _ _ (hS _ _ hwu) huv⟩

/-- T and 5 are together valid on a frame exactly when its relation is
    an equivalence relation. -/
theorem T5_iff_equivalence (R : W → W → Prop) :
    Valid (schemaT R) ∧ Valid (schema5 R) ↔ Equivalence R := by
  rw [T_iff_reflexive, five_iff_euclidean, equivalence_iff_reflexive_euclidean]

/-- T, 4 and B are together valid on a frame exactly when its relation
    is an equivalence relation. -/
theorem T4B_iff_equivalence (R : W → W → Prop) :
    Valid (schemaT R) ∧ Valid (schema4 R) ∧ Valid (schemaB R) ↔
      Equivalence R := by
  rw [T_iff_reflexive, four_iff_transitive, B_iff_symmetric]
  exact ⟨fun ⟨hR, hT, hS⟩ => ⟨hR, fun h => hS _ _ h, fun h₁ h₂ => hT _ _ _ h₁ h₂⟩,
         fun hE => ⟨hE.refl, fun _ _ _ => hE.trans, fun _ _ => hE.symm⟩⟩

/-- The universal relation is an equivalence relation. -/
theorem Universal.equivalence {R : W → W → Prop} (hU : Universal R) :
    Equivalence R :=
  ⟨fun w => hU w w, fun _ => hU _ _, fun _ _ => hU _ _⟩

/-- Two worlds, each accessing only itself. -/
def twoCells : Bool → Bool → Prop := fun w v => w = v

theorem twoCells_equivalence : Equivalence twoCells :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- The S5 schemas hold on `twoCells`, whose relation is not universal:
    the S5 schemas do not force universality. -/
theorem S5_not_universal :
    Valid (schemaT twoCells) ∧ Valid (schema5 twoCells) ∧
      ¬ Universal twoCells :=
  ⟨((T5_iff_equivalence _).mpr twoCells_equivalence).1,
   ((T5_iff_equivalence _).mpr twoCells_equivalence).2,
   fun h => Bool.noConfusion (h true false)⟩

/-! ## Equivalence classes -/

/-- The worlds accessible from w.  Under an equivalence relation these
    form the equivalence class of w. -/
def Cell (R : W → W → Prop) (w : W) : Type := {v // R w v}

/-- On an equivalence class, the relation is universal. -/
theorem cell_universal {R : W → W → Prop} (hE : Equivalence R) (w : W)
    (u v : Cell R w) : R u.val v.val :=
  hE.trans (hE.symm u.property) v.property

/-- Under an equivalence relation, necessity at any world of the class
    of w is truth throughout that class. -/
theorem box_iff_cell {R : W → W → Prop} (hE : Equivalence R) (w : W)
    (p : W → Prop) (u : Cell R w) :
    box R p u.val ↔ ∀ v : Cell R w, p v.val :=
  ⟨fun h v => h v.val (cell_universal hE w u v),
   fun h v huv => h ⟨v, hE.trans u.property huv⟩⟩

/-- Under an equivalence relation, possibility at any world of the
    class of w is truth somewhere in that class. -/
theorem dia_iff_cell {R : W → W → Prop} (hE : Equivalence R) (w : W)
    (p : W → Prop) (u : Cell R w) :
    dia R p u.val ↔ ∃ v : Cell R w, p v.val := by
  rw [dia_iff_exists]
  exact ⟨fun ⟨v, huv, hp⟩ => ⟨⟨v, hE.trans u.property huv⟩, hp⟩,
         fun ⟨v, hp⟩ => ⟨v.val, cell_universal hE w u v, hp⟩⟩

end Correspondence
