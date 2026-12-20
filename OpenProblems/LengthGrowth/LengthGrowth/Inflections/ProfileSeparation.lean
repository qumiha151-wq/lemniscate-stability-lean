import LengthGrowth.Inflections.ExactSeparation

/-! # A stationary rotating profile with an explicit transversality margin -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Inflections
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
open LengthGrowth.RotatingFront

open Barrier Real

structure Clear (a : Profile) : Prop where
  local_bound : ∀ s ∈ Icc (0:ℝ) 48, ∃ t ∈ Icc (0:ℝ) π, Barrier.clock t = s ∧
    1/4 < draw alpha t * a.p s + draw beta t * a.k s
  tail : ∀ s, 48 ≤ s → 1/2 < a.k s

theorem clear_profile : ∃ a : Profile, Matching.Front a ∧ Clear a := by
  obtain ⟨a,p,hp,hk,hf,hg,_,ha,hs,ht⟩ := Data.sound.realizes Data.fits
  have init : Matching.profileState a 0 = trial Data.core Data.colA Data.colB p 0 :=
    (ha 0 (by constructor <;> norm_num)).trans (flight_start _ _ _ p)
  rw [Data.fits.initial] at init
  have sl : a.p 0 = Matching.seedP+slopeShift p := congrFun init 1
  have fr : a.w = Tail.seedW+spinShift p := congrFun init 4
  refine ⟨a,⟨⟨hk,hf,hg⟩,?_,?_,extend_parity hs,transfer ht⟩,⟨?_,?_⟩⟩
  · rw [sl]
    unfold Matching.seedP
    have u := abs_lt.mp (shift_bounds hp).1
    constructor <;> linarith only [u]
  · rw [fr]
    unfold Tail.seedW
    have u := abs_lt.mp (shift_bounds hp).2
    constructor <;> linarith only [u]
  · intro s i
    obtain ⟨t,j,r,h⟩ := separated hp i
    have h0 : a.k s = selectedFlight p s 0 := congrFun (ha s i) 0
    have h1 : a.p s = selectedFlight p s 1 := congrFun (ha s i) 1
    exact ⟨t,j,r,by rwa [h0,h1]⟩
  intro s i
  have h := ht (s-48) (by linarith)
  rw [show 48 + (s-48)=s by ring] at h
  have d : ‖a.k s - 1‖ ≤ Short.tube * exp (-(s-48)/5) :=
    (norm_le_pi_norm _ (0 : Fin 4)).trans h
  have b : exp (-(s-48)/5) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  rw [Real.norm_eq_abs] at d
  unfold Short.tube at d
  linarith only [(abs_le.mp d).1,b]

end LengthGrowth.Inflections

#print axioms LengthGrowth.Inflections.clear_profile
