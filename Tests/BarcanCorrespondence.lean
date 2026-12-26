-- Tests/BarcanCorrespondence.lean
import Modality.BarcanCorrespondence
import Spec.Check

open QuantifiedActuality Formula

-- Each Barcan formula corresponds to a condition on how domains vary,
-- on any frame with variable domains.
example (F : Frame) :
    ((∀ (x : Nat) (φ : Formula Unit), ValidOn F (barcan x φ)) ↔ Decreasing F) ∧
    ((∀ (x : Nat) (φ : Formula Unit), ValidOn F (converseBarcan x φ)) ↔ Increasing F) :=
  ⟨barcan_valid_iff () F, converseBarcan_valid_iff () F⟩

-- The local versions, at a single world.
example (F : Frame) (w : F.W) :
    ((∀ (x : Nat) (φ : Formula Unit), TrueAt F w (barcan x φ)) ↔ DecreasingAt F w) ∧
    ((∀ (x : Nat) (φ : Formula Unit), TrueAt F w (converseBarcan x φ)) ↔
      IncreasingAt F w) :=
  ⟨barcan_trueAt_iff () F w, converseBarcan_trueAt_iff () F w⟩

-- On a universal frame, either formula is valid exactly when the domain
-- is constant.
example (F : Frame) (hu : ∀ w v, F.R w v) :
    ((∀ (x : Nat) (φ : Formula Unit), ValidOn F (barcan x φ)) ↔
      ∀ w v d, F.dom w d ↔ F.dom v d) ∧
    ((∀ (x : Nat) (φ : Formula Unit), ValidOn F (converseBarcan x φ)) ↔
      ∀ w v d, F.dom w d ↔ F.dom v d) :=
  ⟨barcan_valid_iff_constant_of_universal () F hu,
   converseBarcan_valid_iff_constant_of_universal () F hu⟩

-- Over universal models, the Barcan formula with actuality is not
-- real-world valid, and the converse Barcan formula is not generally valid.
example :
    ¬ RWValid (UniversalModels (π := Unit)) (barcan 0 (act (E 0))) ∧
    ¬ GValid (UniversalModels (π := Unit)) (converseBarcan 0 (E 0)) :=
  ⟨barcan_act_not_rwValid growing_universal,
   converseBarcan_not_gValid growing_universal⟩

#check_only_core_axioms QuantifiedActuality.barcan_valid_iff
#check_only_core_axioms QuantifiedActuality.converseBarcan_valid_iff
#check_only_core_axioms QuantifiedActuality.barcan_valid_iff_converse_of_symmetric
#check_only_core_axioms QuantifiedActuality.barcan_valid_iff_constant_of_universal
#check_only_core_axioms QuantifiedActuality.converseBarcan_valid_iff_constant_of_universal
#check_only_core_axioms QuantifiedActuality.barcan_act_not_rwValid
#check_only_core_axioms QuantifiedActuality.converseBarcan_not_gValid
