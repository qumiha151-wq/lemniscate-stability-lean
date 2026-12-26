import LengthGrowth.LongChords.ChordIntegral
import LengthGrowth.ActualFlow.NashSharp

/-! # A single intrinsic chord scale detects fourth-root growth -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace LengthGrowth
namespace LongChords

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}

namespace Trajectory
open FreeElasticScalar

variable (f : ForwardImmersion)
def slice {t : ℝ} (h : 0≤t) := (f.regularPositionAt h).closedFrenetCurve

@[simp] theorem energy (h : 0≤t) : (slice f h).energy = f.energy t :=
  (f.regularPositionAt h).closedFrenetCurve_energy
@[simp] theorem dissipation (h : 0≤t) : (slice f h).dissipation = f.dissipation t :=
  (f.regularPositionAt h).closedFrenetCurve_dissipation
@[simp] theorem period (h : 0≤t) : (slice f h).period = f.length t := rfl

theorem shifted (h : 1≤t) : fourthRoot (1+t)≤2*fourthRoot t := by
  have ht : 0<t := zero_lt_one.trans_le h
  have a := fourthRoot_pos ht
  have b := fourthRoot_pos (show 0<1+t by positivity)
  apply (pow_le_pow_iff_left₀ b.le (by positivity) (by decide : 4≠0)).mp
  rw [fourthRoot_pow_four (by positivity),mul_pow,fourthRoot_pow_four ht.le]
  linarith only [h]

theorem scaled_length (h : f.HasQuarterLengthBound) :
    ∃ K : ℝ, ∀ t, 1≤t → f.length t/fourthRoot t ≤ K := by
  obtain ⟨K,p,b⟩ := h
  refine ⟨2*K,fun t ht => ?_⟩
  have a := zero_lt_one.trans_le ht
  apply (div_le_iff₀ (fourthRoot_pos a)).mpr
  exact ((b t a.le).trans (mul_le_mul_of_nonneg_left (shifted ht) p.le)).trans_eq (by ring)
end Trajectory

end

/-! ## A positive barrier detects slow dissipation -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}

namespace Trajectory
open FreeElasticScalar
variable (f : ForwardImmersion)
def record (t : ℝ) := t*f.energy t^4

theorem excess (hf : f.IsNormalFEF) (ht : 0<t)
    (quick : f.energy t < t*f.dissipation t) :
    ∃ d<0, HasDerivWithinAt (record f) d (Ici 0) t := by
  have e := f.energy_pos ht.le
  have p : 0 < (f.energy t)^3*(4*(t*f.dissipation t)-f.energy t) :=
    mul_pos (by positivity) (by linarith only [e,quick])
  refine ⟨_,?_,((hasDerivAt_id' t).mul ((f.energy_hasDerivAt_normal hf ht).pow 4)).hasDerivWithinAt⟩
  norm_num
  linarith only [p]

def WindowBound (K : ℝ) : Prop :=
  ∀ (s : ℝ) (h : 1≤s) (W : ℝ),
    Test.Window (slice f (zero_le_one.trans h)) (fourthRoot s) W →
    fourthRoot s*f.energy s ≤ K*W

theorem on_barrier (hf : f.IsNormalFEF) (hyp : WindowBound f K) (h : 0≤s)
    (hs : f.energy 0^4 < record f s)
    (hB : (max 1 (16777216*K^3))^4 < record f s) :
    ∃ d<0, HasDerivWithinAt (record f) d (Ici 0) s := by
  have a : 1≤s := by
    by_contra! bad
    have m := f.energy_antitoneOn hf (a:=0) (b:=s) (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h
    exact hs.not_ge ((mul_le_of_le_one_left (by positivity) bad.le).trans
      (pow_le_pow_left₀ (f.energy_nonneg _) m 4))
  have b := zero_lt_one.trans_le a
  have p := fourthRoot_pos b
  have z : max 1 (16777216*K^3) < fourthRoot s * f.energy s := by
    by_contra! bad
    have l := pow_le_pow_left₀ (mul_nonneg p.le (f.energy_nonneg _)) bad 4
    rw [mul_pow,fourthRoot_pow_four h] at l
    exact hB.not_ge l
  apply excess f hf b
  by_contra! slow
  obtain ⟨W,q⟩ := Test.select (slice f (zero_le_one.trans a)) p (by
    rw [energy];exact (le_max_left _ _).trans z.le) (by
    rw [energy,dissipation,fourthRoot_pow_four h];exact slow)
  have y := q.cost (K:=K) (by rw [energy];exact hyp s a W q)
  rw [energy] at y
  exact z.not_ge (y.trans (le_max_right _ _))

end Trajectory

end

/-! ## A uniform bound at slow windows suffices -/

section
open Complex (I)
open ActualFlow ActualFlow.ForwardImmersion
variable {c : ClosedFrenetCurve} {r a b h s t x y z u v k M K W E B D : ℝ} {e : ℂ}

namespace Trajectory
open FreeElasticScalar
variable (f : ForwardImmersion)
theorem from_windows (hf : f.IsNormalFEF) (hyp : WindowBound f K) :
    f.HasQuarterLengthBound := by
  apply f.quarter_length_of_quarter_energy hf
  let C := f.energy 0^4+(max 1 (16777216*K^3))^4+1
  have cp : 0<C := by unfold C; positivity
  refine ⟨fourthRoot (f.energy 0^4+C),fourthRoot_pos (by positivity),?_⟩
  intro t ht
  have b : record f t ≤ C := by
    apply DefectFour.sublevel_forward ht
    · exact continuousOn_id.mul (f.energy_continuousOn.pow 4)
    · simpa only [record,zero_mul] using cp.le
    intro s hs z
    apply on_barrier f hf hyp hs
    · rw [z];unfold C;linarith only [show 0≤(max 1 (16777216*K^3))^4 by positivity]
    · rw [z];unfold C;linarith only [show 0≤f.energy 0^4 by positivity]
  have u : 0<1+t := by positivity
  have r := fourthRoot_pos u
  have m := f.energy_antitoneOn hf (a:=0) (b:=t) (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  apply (le_div_iff₀ r).mpr
  apply (pow_le_pow_iff_left₀ (mul_nonneg (f.energy_nonneg t) r.le)
    (fourthRoot_pos (by positivity)).le (by decide : 4≠0)).mp
  rw [mul_pow,fourthRoot_pow_four u.le,fourthRoot_pow_four (by positivity)]
  unfold record at b
  linarith only [b,pow_le_pow_left₀ (f.energy_nonneg _) m 4]

/-- One intrinsic chord length, with periodic lift even if it crosses the seam. -/
def ChordBound : Prop :=
  ∃ B : ℝ, ∀ t (h : 1≤t), Test.cost (slice f (zero_le_one.trans h)) (fourthRoot t) ≤ B

theorem chord_criterion (hf : f.IsNormalFEF) : f.HasQuarterLengthBound ↔ ChordBound f := by
  constructor
  · intro h
    obtain ⟨K,b⟩ := scaled_length f h
    refine ⟨K,fun t ht => ?_⟩
    exact (Test.cost_bound _ (fourthRoot_pos (zero_lt_one.trans_le ht))).trans (b t ht)
  rintro ⟨B,h⟩
  apply from_windows f hf (K:=400*B)
  intro t ht W p
  simpa only [energy] using p.by_chord (h t ht)
end Trajectory

end

end LongChords

end LengthGrowth

#print axioms LengthGrowth.LongChords.Trajectory.scaled_length
#print axioms LengthGrowth.LongChords.Trajectory.on_barrier
#print axioms LengthGrowth.LongChords.Trajectory.chord_criterion
