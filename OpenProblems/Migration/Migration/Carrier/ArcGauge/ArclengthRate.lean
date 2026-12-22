import Migration.Carrier.ArcGauge.FirstVariation

/-! # Normalized arclength and the classical total length derivative at both junctions -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ArcGauge

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

def stretch (γ : ℝ → ℂ) := lengthTo γ (2*π) / (2*π)
def dilationRate (κ : ℝ) (γ : ℝ → ℂ) := -workTo κ γ (2*π) / (2*π)
def coordinate (γ : ℝ → ℂ) (x : ℝ) := lengthTo γ x / stretch γ

theorem cycle_pos : 0 < 2*π := by positivity

theorem cyclic_d {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (u : Function.Periodic f (2*π)) :
    Function.Periodic (deriv f) (2*π) := by
  intro x
  rw [← deriv_comp_add_const f,show (fun x => f (x+2*π)) = f from funext u]

theorem per_slide (c : Function.Periodic γ (2*π)) (w : Function.Periodic η (2*π)) :
    Function.Periodic (slide γ η) (2*π) := by
  intro x
  simp only [slide,tangent_ratio,Flow.speed,cyclic_d c x,w x]

theorem stretch_variation (d : Immersion a b X) (v : FaceVelocity a b κ X V)
    (p : a < b) (h : t ∈ Icc a b) :
    HasDerivWithinAt (fun s => stretch (X s)) (dilationRate κ (X t)) (Icc a b) t := by
  have u := per_slide (d.closed t h) (periodic_velocity d v p h) 0
  rw [zero_add] at u
  have w := (first_variation d v h (2*π)).div_const (2*π)
  rw [u,sub_self,zero_sub] at w
  exact w

theorem length_d (d : Immersion a b X) (h : t ∈ Icc a b) (x : ℝ) :
    HasDerivAt (lengthTo (X t)) (Flow.speed (X t) x) x :=
  ((at_slice (speed_cont d) h).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem stretch_pos (d : Immersion a b X) (h : t ∈ Icc a b) :
    0 < stretch (X t) := by
  have m : StrictMono (lengthTo (X t)) :=
    strictMono_of_deriv_pos (fun y => (length_d d h y).deriv.symm ▸
      (show 0 < Flow.speed (X t) y from norm_pos_iff.mpr (d.speed _ h y)))
  apply div_pos _ cycle_pos
  simpa [lengthTo] using m cycle_pos

theorem length_shift (d : Immersion a b X) (h : t ∈ Icc a b) (x : ℝ) :
    lengthTo (X t) (x+2*π) = lengthTo (X t) x + lengthTo (X t) (2*π) := by
  have p : Function.Periodic (Flow.speed (X t)) (2*π) :=
    fun y => congrArg norm (cyclic_d (d.closed _ h) y)
  have m := at_slice (speed_cont d) h
  rw [lengthTo,← intervalIntegral.integral_add_adjacent_intervals
    (m.intervalIntegrable 0 x) (m.intervalIntegrable x (x+2*π)),
    p.intervalIntegral_add_eq x 0,zero_add]
  rfl

theorem coord_shift (d : Immersion a b X) (h : t ∈ Icc a b) (x : ℝ) :
    coordinate (X t) (x+2*π) = coordinate (X t) x + 2*π := by
  have r : lengthTo (X t) (2*π) = 2*π*stretch (X t) := by
    rw [stretch,mul_div_cancel₀ _ cycle_pos.ne']
  rw [coordinate,length_shift d h,r,add_div,mul_div_cancel_right₀ _ (stretch_pos d h).ne']
  rfl

end

/-! ## The derivative of the total length crosses both time faces -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

def tangentFlux (κ : ℝ) (γ : ℝ → ℂ) (x : ℝ) :=
  workTo κ γ x + coordinate γ x * dilationRate κ γ

theorem coord_self (d : Immersion a b X) (h : t ∈ Icc a b) :
    coordinate (X t) (2*π) = 2*π := by
  simpa [coordinate,lengthTo] using coord_shift d h 0

theorem coord_x (d : Immersion a b X) (h : t ∈ Icc a b) (x : ℝ) :
    HasDerivAt (coordinate (X t)) (Flow.speed (X t) x / stretch (X t)) x :=
  (length_d d h x).div_const _

theorem coordinate_time (d : Immersion a b X) (v : FaceVelocity a b κ X V)
    (p : a < b) (h : t ∈ Icc a b) (x : ℝ) :
    HasDerivWithinAt (fun s => coordinate (X s) x)
      ((slide (X t) (V t) x - slide (X t) (V t) 0 - tangentFlux κ (X t) x) /
        stretch (X t)) (Icc a b) t := by
  have n := (stretch_pos d h).ne'
  apply ((first_variation d v h x).div (stretch_variation d v p h) n).congr_deriv
  unfold tangentFlux coordinate
  field_simp
  ring

theorem stretch_cont (d : Immersion a b X) :
    Continuous (fun s : Icc a b => stretch (X s)) :=
  ((length_cont d).comp (continuous_id.prodMk continuous_const)).div_const _

theorem dilation_cont (d : Immersion a b X) (κ : ℝ) :
    Continuous (fun s : Icc a b => dilationRate κ (X s)) :=
  ((work_cont d κ).comp (continuous_id.prodMk continuous_const)).neg.div_const _

theorem coordinate_cont (d : Immersion a b X) :
    Continuous (family a b (fun s => coordinate (X s))) :=
  (length_cont d).div ((stretch_cont d).comp continuous_fst)
    (fun p => (stretch_pos d p.1.property).ne')

theorem flux_cont (d : Immersion a b X) (κ : ℝ) :
    Continuous (family a b (fun s => tangentFlux κ (X s))) :=
  (work_cont d κ).add ((coordinate_cont d).mul ((dilation_cont d κ).comp continuous_fst))

def LengthLaw (a b κ : ℝ) (X : ℝ → ℝ → ℂ) :=
  ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => stretch (X s)) (dilationRate κ (X t)) (Icc a b) t

theorem length_law (d : Segment a b κ X) (p : a < b) : LengthLaw a b κ X := by
  obtain ⟨_,v⟩ := d.faces p
  exact fun _ h => stretch_variation d.immersion v p h

theorem join_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} (l : a ≤ c) (k : c ≤ b)
    (u : ∀ t ∈ Icc a c, HasDerivWithinAt f (g t) (Icc a c) t)
    (v : ∀ t ∈ Icc c b, HasDerivWithinAt f (g t) (Icc c b) t)
    (w : t ∈ Icc a b) : HasDerivWithinAt f (g t) (Icc a b) t := by
  rcases lt_trichotomy t c with r|r|r
  · exact (u t ⟨w.1,r.le⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Iio c,Iio_mem_nhds r,fun _ z => ⟨z.2.1,z.1.le⟩⟩)
  · subst t
    have h := (u c (right_mem_Icc.mpr l)).union (v c (left_mem_Icc.mpr k))
    rwa [Icc_union_Icc_eq_Icc l k] at h
  exact (v t ⟨r.le,w.2⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Ioi c,Ioi_mem_nhds r,fun _ z => ⟨z.1.le,z.2.2⟩⟩)

theorem LengthLaw.join (l : a ≤ c) (k : c ≤ b)
    (d : LengthLaw a c κ X) (e : LengthLaw c b κ X) : LengthLaw a b κ X :=
  fun _ h => join_derivative (g:=fun t => dilationRate κ (X t)) l k d e h

theorem full_length (d : Across a c b 0 X) : LengthLaw a b 0 X :=
  LengthLaw.join d.before.le (d.after.trans d.later).le (length_law d.early d.before)
    (LengthLaw.join d.after.le d.later.le
      (length_law d.middle d.after) (length_law d.late d.later))

end

end ArcGauge

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ArcGauge.stretch_variation
#print axioms MigrationGeometry.Carrier.ArcGauge.coord_shift
#print axioms MigrationGeometry.Carrier.ArcGauge.coordinate_time
#print axioms MigrationGeometry.Carrier.ArcGauge.full_length
