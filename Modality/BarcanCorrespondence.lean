import Modality.QuantifiedActuality

/-
  THE BARCAN FORMULAS AND VARIABLE DOMAINS

  Frame correspondence for the quantified modal logic of
  Modality/QuantifiedActuality.lean.  A frame with variable domains is a
  Kripke frame together with a domain of objects and an assignment of
  domains to worlds; the models on a frame add an actual world and an
  interpretation of the predicate symbols.

  * The Barcan formula `∀x□φ → □∀xφ` is true at a world w in every
    model on a frame, for every φ, exactly when the domains of the
    worlds accessible from w are included in the domain of w
    (`barcan_trueAt_iff`).  It is valid on a frame exactly when domains
    do not grow along the accessibility relation (`barcan_valid_iff`).
  * The converse Barcan formula `□∀xφ → ∀x□φ` corresponds in the same
    way to domains that do not shrink (`converseBarcan_trueAt_iff`,
    `converseBarcan_valid_iff`).
  * On a symmetric frame the two conditions coincide, so the Barcan
    formula is valid exactly when its converse is
    (`barcan_valid_iff_converse_of_symmetric`); on a universal frame
    both are valid exactly when the domain is constant
    (`barcan_valid_iff_constant_of_universal`).
  * With the actuality operator, the Barcan formula fails at the actual
    world of the growing countermodel: `∀x□𝒜E x → □∀x𝒜E x` is not
    real-world valid over universal models
    (`barcan_act_not_rwValid`).  The converse Barcan formula
    `□∀x E x → ∀x□E x` is not generally valid there
    (`converseBarcan_not_gValid`).

  The one-place instance `P x` of each schema already forces its frame
  condition, so the correspondences hold for any type of predicate
  symbols that has at least one symbol.

  Nothing here depends on the axioms of the development; the file uses
  only Lean's own logic.
-/

namespace QuantifiedActuality

namespace Formula

variable {π : Type}

/-- The Barcan formula: `∀x□φ → □∀xφ`. -/
def barcan (x : Nat) (φ : Formula π) : Formula π :=
  impl (all x (box φ)) (box (all x φ))

/-- The converse Barcan formula: `□∀xφ → ∀x□φ`. -/
def converseBarcan (x : Nat) (φ : Formula π) : Formula π :=
  impl (box (all x φ)) (all x (box φ))

end Formula

open Formula

variable {π : Type}

/-- A Kripke frame with variable domains. -/
structure Frame where
  W   : Type
  R   : W → W → Prop
  D   : Type
  dom : W → D → Prop

/-- The model on a frame with a given actual world and interpretation. -/
def Frame.model (F : Frame) (actual : F.W) (interp : π → F.W → List F.D → Prop) :
    Model π :=
  ⟨F.W, F.R, actual, F.D, F.dom, interp⟩

/-- The frame of a model. -/
def Model.frame (M : Model π) : Frame :=
  ⟨M.W, M.R, M.D, M.dom⟩

/-- φ is true at w on F: true at w in every model on F, under every
    assignment. -/
def TrueAt (F : Frame) (w : F.W) (φ : Formula π) : Prop :=
  ∀ actual interp g, sat (F.model actual interp) φ w g

/-- φ is valid on F: true at every world of F. -/
def ValidOn (F : Frame) (φ : Formula π) : Prop :=
  ∀ w, TrueAt F w φ

/-- Domains do not grow from w: every object of a world accessible from
    w is an object of w. -/
def DecreasingAt (F : Frame) (w : F.W) : Prop :=
  ∀ v, F.R w v → ∀ d, F.dom v d → F.dom w d

/-- Domains do not shrink from w: every object of w is an object of
    every world accessible from w. -/
def IncreasingAt (F : Frame) (w : F.W) : Prop :=
  ∀ v, F.R w v → ∀ d, F.dom w d → F.dom v d

/-- Domains do not grow along the accessibility relation. -/
def Decreasing (F : Frame) : Prop := ∀ w, DecreasingAt F w

/-- Domains do not shrink along the accessibility relation. -/
def Increasing (F : Frame) : Prop := ∀ w, IncreasingAt F w

/-- The interpretation under which every predicate is true of exactly
    the objects of the world `u` picks: of a fixed world w, or of the
    world of evaluation. -/
private def domInterp (F : Frame) (pick : F.W → F.W) :
    π → F.W → List F.D → Prop :=
  fun _ u l => ∀ e ∈ l, F.dom (pick u) e

private theorem sat_pred_update (F : Frame) (pick : F.W → F.W) (P : π)
    (a : F.W) (u : F.W) (g : Nat → F.D) (d : F.D) :
    sat (F.model a (domInterp F pick)) (pred P [0]) u (update g 0 d) ↔
      F.dom (pick u) d := by
  show (∀ e ∈ [update g 0 d 0], F.dom (pick u) e) ↔ _
  rw [update_same]
  exact ⟨fun h => h d (List.mem_singleton.mpr rfl),
         fun h e he => (List.mem_singleton.mp he) ▸ h⟩

/-! ## The Barcan formula -/

/-- If domains do not grow from w, every instance of the Barcan formula
    is true at w. -/
theorem barcan_trueAt_of_decreasingAt (F : Frame) (w : F.W) (h : DecreasingAt F w)
    (x : Nat) (φ : Formula π) : TrueAt F w (barcan x φ) :=
  fun _ _ _ hall v hv d hd => hall d (h v hv d hd) v hv

/-- If the instance `∀x□P x → □∀x P x` is true at w, domains do not
    grow from w. -/
theorem decreasingAt_of_barcan_trueAt (F : Frame) (w : F.W) (P : π)
    (h : TrueAt F w (barcan 0 (pred P [0]))) : DecreasingAt F w := by
  intro v hv d hd
  have hb := h w (domInterp F fun _ => w) (fun _ => d)
  have hant : sat (F.model w (domInterp F fun _ => w)) (all 0 (box (pred P [0]))) w
      (fun _ => d) :=
    fun e he u _ => (sat_pred_update F (fun _ => w) P w u _ e).mpr he
  exact (sat_pred_update F (fun _ => w) P w v _ d).mp (hb hant v hv d hd)

/-- The Barcan formula is true at w on a frame exactly when domains do
    not grow from w. -/
theorem barcan_trueAt_iff (P : π) (F : Frame) (w : F.W) :
    (∀ (x : Nat) (φ : Formula π), TrueAt F w (barcan x φ)) ↔ DecreasingAt F w :=
  ⟨fun h => decreasingAt_of_barcan_trueAt F w P (h 0 _),
   fun h => barcan_trueAt_of_decreasingAt F w h⟩

/-- The Barcan formula is valid on a frame exactly when domains do not
    grow along the accessibility relation. -/
theorem barcan_valid_iff (P : π) (F : Frame) :
    (∀ (x : Nat) (φ : Formula π), ValidOn F (barcan x φ)) ↔ Decreasing F :=
  ⟨fun h w => (barcan_trueAt_iff P F w).mp fun x φ => h x φ w,
   fun h x φ w => barcan_trueAt_of_decreasingAt F w (h w) x φ⟩

/-! ## The converse Barcan formula -/

/-- If domains do not shrink from w, every instance of the converse
    Barcan formula is true at w. -/
theorem converseBarcan_trueAt_of_increasingAt (F : Frame) (w : F.W)
    (h : IncreasingAt F w) (x : Nat) (φ : Formula π) :
    TrueAt F w (converseBarcan x φ) :=
  fun _ _ _ hbox d hd v hv => hbox v hv d (h v hv d hd)

/-- If the instance `□∀x P x → ∀x□P x` is true at w, domains do not
    shrink from w. -/
theorem increasingAt_of_converseBarcan_trueAt (F : Frame) (w : F.W) (P : π)
    (h : TrueAt F w (converseBarcan 0 (pred P [0]))) : IncreasingAt F w := by
  intro v hv d hd
  have hb := h w (domInterp F id) (fun _ => d)
  have hant : sat (F.model w (domInterp F id)) (box (all 0 (pred P [0]))) w
      (fun _ => d) :=
    fun u _ e he => (sat_pred_update F id P w u _ e).mpr he
  exact (sat_pred_update F id P w v _ d).mp (hb hant d hd v hv)

/-- The converse Barcan formula is true at w on a frame exactly when
    domains do not shrink from w. -/
theorem converseBarcan_trueAt_iff (P : π) (F : Frame) (w : F.W) :
    (∀ (x : Nat) (φ : Formula π), TrueAt F w (converseBarcan x φ)) ↔
      IncreasingAt F w :=
  ⟨fun h => increasingAt_of_converseBarcan_trueAt F w P (h 0 _),
   fun h => converseBarcan_trueAt_of_increasingAt F w h⟩

/-- The converse Barcan formula is valid on a frame exactly when
    domains do not shrink along the accessibility relation. -/
theorem converseBarcan_valid_iff (P : π) (F : Frame) :
    (∀ (x : Nat) (φ : Formula π), ValidOn F (converseBarcan x φ)) ↔ Increasing F :=
  ⟨fun h w => (converseBarcan_trueAt_iff P F w).mp fun x φ => h x φ w,
   fun h x φ w => converseBarcan_trueAt_of_increasingAt F w (h w) x φ⟩

/-! ## Symmetric and universal frames -/

/-- On a symmetric frame, domains do not grow exactly when they do not
    shrink. -/
theorem decreasing_iff_increasing_of_symmetric (F : Frame)
    (hs : ∀ w v, F.R w v → F.R v w) : Decreasing F ↔ Increasing F :=
  ⟨fun h w v hv d hd => h v w (hs w v hv) d hd,
   fun h w v hv d hd => h v w (hs w v hv) d hd⟩

/-- On a symmetric frame, the Barcan formula is valid exactly when its
    converse is. -/
theorem barcan_valid_iff_converse_of_symmetric (P : π) (F : Frame)
    (hs : ∀ w v, F.R w v → F.R v w) :
    (∀ (x : Nat) (φ : Formula π), ValidOn F (barcan x φ)) ↔
      (∀ (x : Nat) (φ : Formula π), ValidOn F (converseBarcan x φ)) := by
  rw [barcan_valid_iff P, converseBarcan_valid_iff P]
  exact decreasing_iff_increasing_of_symmetric F hs

/-- On a universal frame, the Barcan formula is valid exactly when the
    domain is constant. -/
theorem barcan_valid_iff_constant_of_universal (P : π) (F : Frame)
    (hu : ∀ w v, F.R w v) :
    (∀ (x : Nat) (φ : Formula π), ValidOn F (barcan x φ)) ↔
      ∀ w v d, F.dom w d ↔ F.dom v d := by
  rw [barcan_valid_iff P]
  exact ⟨fun h w v d => ⟨h v w (hu v w) d, h w v (hu w v) d⟩,
         fun h w v _ d hd => (h v w d).mp hd⟩

/-- On a universal frame, the converse Barcan formula is valid exactly
    when the domain is constant. -/
theorem converseBarcan_valid_iff_constant_of_universal (P : π) (F : Frame)
    (hu : ∀ w v, F.R w v) :
    (∀ (x : Nat) (φ : Formula π), ValidOn F (converseBarcan x φ)) ↔
      ∀ w v d, F.dom w d ↔ F.dom v d := by
  rw [← barcan_valid_iff_converse_of_symmetric P F (fun w v _ => hu v w)]
  exact barcan_valid_iff_constant_of_universal P F hu

/-! ## Classes of models -/

/-- Over constant-domain models, the Barcan formula is generally
    valid. -/
theorem barcan_gValid_constant (x : Nat) (φ : Formula π) :
    GValid ConstantDomain (barcan x φ) :=
  fun M hM w g =>
    barcan_trueAt_of_decreasingAt M.frame w (fun v _ d hd => (hM v w d).mp hd) x φ
      M.actual M.interp g

/-- Over constant-domain models, the converse Barcan formula is
    generally valid. -/
theorem converseBarcan_gValid_constant (x : Nat) (φ : Formula π) :
    GValid ConstantDomain (converseBarcan x φ) :=
  fun M hM w g =>
    converseBarcan_trueAt_of_increasingAt M.frame w (fun v _ d hd => (hM w v d).mp hd)
      x φ M.actual M.interp g

/-- At the actual world of the growing countermodel, the Barcan
    instance `∀x□𝒜E x → □∀x𝒜E x` fails: everything that exists actually
    exists necessarily, but at the other world something exists that
    does not actually exist. -/
theorem growing_barcan_act_fails (g : Nat → Bool) :
    ¬ sat (growing π) (barcan 0 (act (E 0))) true g := by
  intro h
  have hant : sat (growing π) (all 0 (box (act (E 0)))) true g := by
    intro d hd _ _
    show sat (growing π) (E 0) true (update g 0 d)
    rw [sat_E, update_same]
    exact hd
  have hc : sat (growing π) (E 0) true (update g 0 false) :=
    h hant false trivial false (fun h' => Bool.noConfusion h')
  rw [sat_E, update_same] at hc
  exact Bool.noConfusion (hc rfl)

/-- For any class containing the growing countermodel, the Barcan
    formula with actuality is not real-world valid. -/
theorem barcan_act_not_rwValid {C : ModelClass π} (hC : C (growing π)) :
    ¬ RWValid C (barcan 0 (act (E 0))) :=
  fun h => growing_barcan_act_fails (fun _ => true) (h _ hC _)

/-- At the non-actual world of the growing countermodel, the converse
    Barcan instance `□∀x E x → ∀x□E x` fails: necessarily everything
    exists, but an object of that world does not exist at the actual
    one. -/
theorem growing_converseBarcan_fails (g : Nat → Bool) :
    ¬ sat (growing π) (converseBarcan 0 (E 0)) false g := by
  intro h
  have hant : sat (growing π) (box (all 0 (E 0))) false g :=
    fun v _ => allExist_gValid (growing π) trivial v g
  have hc : sat (growing π) (E 0) true (update g 0 false) :=
    h hant false (fun h' => Bool.noConfusion h') true trivial
  rw [sat_E, update_same] at hc
  exact Bool.noConfusion (hc rfl)

/-- For any class containing the growing countermodel, the converse
    Barcan formula is not generally valid. -/
theorem converseBarcan_not_gValid {C : ModelClass π} (hC : C (growing π)) :
    ¬ GValid C (converseBarcan 0 (E 0)) :=
  fun h => growing_converseBarcan_fails (fun _ => true) (h _ hC false _)

end QuantifiedActuality
