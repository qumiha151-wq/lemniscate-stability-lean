import SolitonClassification.Spiral.RotatingExistence

/-! # Unique rotation and time limits for every selection of shooting roots -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Spiral

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

/-- Arbitrary choices of shooting roots along indices tending to infinity. -/
structure Family (L A q K a b : ℝ) where
  pitch : PitchRange q a b
  label : ℕ → ℕ
  grows : Tendsto label atTop atTop
  trip : ∀ i, Trip L A q K a b (label i)

theorem Box.family (p : Box L A q K) (g : PitchRange q a b) :
    ∃ (N : ℕ) (d : Family L A q K a b), ∀ i, d.label i = i+N := by
  obtain ⟨N,c⟩ := eventually_atTop.1 (p.trips g)
  have f (i : ℕ) : i ≤ i+N := Nat.le_add_right i N
  exact ⟨N,⟨g,fun i => i+N,tendsto_atTop_mono f tendsto_id,
    fun i => Classical.choice (c _ (Nat.le_add_left N i))⟩,fun _ => rfl⟩

namespace Family
variable (d : Family L A q K a b)

def arc (i : ℕ) := (d.trip i).arc
def time (i : ℕ) := (d.trip i).t
def pair (i : ℕ) := ((d.arc i).speed,d.time i)
def sub {j : ℕ → ℕ} (h : Tendsto j atTop atTop) : Family L A q K a b :=
  ⟨d.pitch,d.label ∘ j,d.grows.comp h,fun i => d.trip (j i)⟩

theorem radius : Tendsto (fun i => (d.arc i).R) atTop atTop := by
  apply tendsto_atTop.2
  intro r
  filter_upwards [(goal_top.comp d.grows).eventually
    (eventually_ge_atTop (high*r^6))] with i h
  exact ((d.trip i).large _ h).le

theorem in_box (i : ℕ) : d.pair i ∈ (Icc a b) ×ˢ times :=
  ⟨(d.trip i).speed,(d.trip i).window⟩

theorem limit_id (g : Inlet q p) {B t : ℝ} (v : t ∈ times)
    (c : Tendsto d.pair atTop (𝓝 (B,t))) :
    (B,t) = (-g.coefficient/primitive Ray.center,Ray.center) := by
  have e : Far d.arc B := ⟨d.radius,(continuous_fst.tendsto _).comp c⟩
  have h : Tendsto d.time atTop (𝓝 t) := (continuous_snd.tendsto _).comp c
  have f := e.projection_at (Ioo_subset_Icc_self (Spiral.inside v)) h
  have l : -(1-γ*t)*waveHeight t = 0 := tendsto_nhds_unique f
    (by simp only [arc,time,Trip.projection_eq]
        exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))
  have k := neg_eq_zero.mp ((mul_eq_zero.mp l).resolve_right
    (Ray.height_pos (Spiral.inside v)).ne')
  have y : t = Ray.center := (eq_div_iff (c:=t) (a:=(1:ℝ)) γ_pos.ne').mpr (by linarith only [k])
  have u := Spiral.inside v
  have r := e.offset_at g u.1 u.2 h
  have m : g.coefficient+B*primitive t=0 := tendsto_nhds_unique r
    (by simp only [arc,time,Trip.offset_eq]
        exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))
  subst t
  exact Prod.ext ((eq_div_iff (primitive_pos v).ne').mpr (by linarith only [m])) rfl

end Family

end

/-! ## Unique time and rotation limits independent of root selection -/

section
variable {L A q K t r s B : ℝ} {z : ℕ → Arc L A q K} {p : Vector4}
open ClosedSimilarity.Limits.Spiral.Frame (mag root lengthSq drop impact drift)

variable {C D : ℝ}

open ClosedSimilarity.Limits.Spiral.Frame (gate Band Budget)

open Ray (endTime waveHeight)
variable {T : ℝ}

variable {w : Arc L A q K} {y : ℕ → ℝ}
open Ray (density)

open Ray (leftTime rightTime center left_pos left_right right_end left_center center_right)

variable {a b : ℝ}

variable {U V : ℝ} {n : ℕ}

variable {d : Family L A q K a b}

theorem center_mem : Ray.center ∈ times := ⟨left_center.le,center_right.le⟩

def Inlet.spin (g : Inlet q p) := -g.coefficient/primitive Ray.center

theorem Inlet.spin_pos (g : Inlet q p) : 0 < g.spin := by
  exact div_pos (by linarith only [g.negative]) (primitive_pos center_mem)

theorem Inlet.spin_agree {r : ℝ} {u : Vector4} (g : Inlet q p) (h : Inlet r u) :
    g.spin = h.spin := by rw [spin,spin,g.agree h]

namespace Family
variable (d : Family L A q K a b)

include d in
theorem inlet : ∃! p, Inlet q p :=
  inlet_exists (d.arc 0).box.height (d.arc 0).box.small

theorem convergence (g : Inlet q p) :
    Tendsto d.pair atTop (𝓝 (g.spin,Ray.center)) := by
  rw [tendsto_def]
  intro s h
  by_contra c
  obtain ⟨j,i,f⟩ := extraction_of_frequently_atTop (not_eventually.mp c)
  obtain ⟨⟨B,t⟩,v,k,l,w⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
    (fun n => d.in_box (j n))
  have m := (d.sub (i.tendsto_atTop.comp l.tendsto_atTop)).limit_id g (B:=B) v.2 w
  rw [m] at w
  obtain ⟨n,e⟩ := (w.eventually h).exists
  exact f (k n) e

theorem far (g : Inlet q p) : Far d.arc g.spin :=
  ⟨d.radius,(continuous_fst.tendsto _).comp (d.convergence g)⟩

theorem center_time : Tendsto d.time atTop (𝓝 Ray.center) := by
  obtain ⟨_,g,_⟩ := d.inlet
  exact (continuous_snd.tendsto _).comp (d.convergence g)

theorem pitch_zero : Tendsto (fun i => (d.arc i).b) atTop (𝓝 0) := by
  obtain ⟨_,g,_⟩ := d.inlet
  exact (d.far g).speed_zero

theorem phase :
    Tendsto (fun i => goal (d.label i)/(d.arc i).R^6) atTop (𝓝 (Ray.mass Ray.center)) := by
  obtain ⟨_,g,_⟩ := d.inlet
  apply ((d.far g).phase_at right_pos right_end d.center_time
    (Eventually.of_forall (fun i => (d.trip i).inside))).congr
  intro i
  exact congrArg (fun u => u/(d.arc i).R^6) (d.trip i).phase_eq

end Family

end

end Spiral

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Spiral.Box.family
#print axioms ClosedSimilarity.Limits.Spiral.Family.radius
#print axioms ClosedSimilarity.Limits.Spiral.Family.limit_id
#print axioms ClosedSimilarity.Limits.Spiral.Inlet.spin_agree
#print axioms ClosedSimilarity.Limits.Spiral.Family.convergence
#print axioms ClosedSimilarity.Limits.Spiral.Family.phase
