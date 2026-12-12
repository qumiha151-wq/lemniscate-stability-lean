import LengthGrowth.ActualFlow.ShortBarrier

noncomputable section
open Real Set
namespace LengthGrowth.RotatingFront.Short
open Tail Matching RealPlanes

variable {α : ℝ} (H : Root seedW α)

/-- The exponentially normalized forward observation at time t. -/
def observe (t : ℝ) : V4 →L[ℝ] V4 :=
  exp (-α*t) • H.model.flow t

theorem observe_bound (x : V4) {t : ℝ} (ht : 0 ≤ t) :
    ‖observe H t x‖ ≤ 6*‖x‖ := by
  rw [observe,smul_apply,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (H.forward x ht) (exp_pos _).le).trans
  rw [←mul_assoc,mul_left_comm,←exp_add,show -α*t+α*t = 0 by ring,exp_zero]
  exact le_of_eq (by ring)

def observations (x : V4) : Set ℝ := (fun t => ‖observe H t x‖) '' Ici 0
def envelope (x : V4) : ℝ := sSup (observations H x)

theorem observe_le (x : V4) {t : ℝ} (ht : 0 ≤ t) :
    ‖observe H t x‖ ≤ envelope H x := by
  have bd : BddAbove (observations H x) := by
    refine ⟨6*‖x‖,?_⟩
    rintro _ ⟨s,hs,rfl⟩
    exact observe_bound H x hs
  exact le_csSup bd (show ‖observe H t x‖ ∈ observations H x from ⟨t,ht,rfl⟩)

theorem envelope_le (x : V4) {r : ℝ} (h : ∀ t, 0 ≤ t → ‖observe H t x‖ ≤ r) :
    envelope H x ≤ r := by
  apply csSup_le (show (observations H x).Nonempty from ⟨_,0,mem_Ici.mpr le_rfl,rfl⟩)
  rintro _ ⟨t,ht,rfl⟩
  exact h t ht

theorem envelope_sub (x y : V4) : envelope H x - envelope H y ≤ 6*‖x-y‖ := by
  rw [sub_le_iff_le_add]
  apply envelope_le
  intro t ht
  have h := observe_bound H (x-y) ht
  rw [map_sub] at h
  exact (norm_le_norm_sub_add _ (observe H t y)).trans (add_le_add h (observe_le H y ht))

theorem envelope_cont : Continuous (envelope H) := by
  suffices LipschitzWith 6 (envelope H) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
  norm_num
  have a := envelope_sub H x y
  have b := envelope_sub H y x
  rw [norm_sub_rev] at b
  exact abs_le.mpr ⟨by linarith only [b],a⟩

/-- The late norm is defined on the same four real coordinates. -/
def late : Control where
  rho := envelope H
  C := 6
  lower x := by
    have z : H.model.flow 0 x = x := (H.model.linearData H.speed).zero x
    simpa [observe,z] using observe_le H x (t:=0) le_rfl
  upper x := envelope_le H x (fun _ ht => observe_bound H x ht)
  cont := envelope_cont H
  nonneg := by norm_num

/-- The generator commutes with the group by differentiation of the
group law in its second argument at zero. -/
theorem commute (t : ℝ) (x : V4) :
    H.model.flow t (linear seedW x) = linear seedW (H.model.flow t x) := by
  let d := H.model.linearData H.speed
  have h (v : V4) : HasDerivAt (fun s => d.D s v) (d.A v) 0 := by
    apply ((d.deriv 0).clm_apply (hasDerivAt_const (0 : ℝ) v)).congr_deriv
    simp [d.zero]
  have e : (fun s => d.D t (d.D s x)) = (fun s => d.D s (d.D t x)) := by
    funext s
    rw [d.group,d.group,add_comm]
  have a : HasDerivAt (fun s => d.D t (d.D s x)) (d.D t (d.A x)) 0 := by
    exact (d.D t).hasFDerivAt.comp_hasDerivAt (0:ℝ) (h x)
  rw [e] at a
  exact a.unique (h _)

end LengthGrowth.RotatingFront.Short
#print axioms LengthGrowth.RotatingFront.Short.late
#print axioms LengthGrowth.RotatingFront.Short.commute
