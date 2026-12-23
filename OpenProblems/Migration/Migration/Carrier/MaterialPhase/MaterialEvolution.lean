import Migration.Carrier.MaterialPhase.PhysicalClock

/-! # Exact phase evolution from a smooth chart on the open past -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace MaterialPhase

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}

def profile (X : Fields) (τ t : ℝ) :=
  Material.curve X (size X τ t) t (angle X t)

namespace Interior
variable (h : Interior X)
include h

theorem pos_smooth (b : t<0) (q : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (pos X)) (t,q) :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp (t,q)
    (contDiff_cos.contDiffAt.comp (t,q) contDiffAt_snd)).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp (t,q)
      (h.height _ b q)).mul contDiffAt_const)

theorem material_t (b : t<0) (a : ℝ) :
    HasDerivAt (fun v => pos X v (angle X v a))
      (velocity X t (angle X t a) - (β X t (angle X t a):ℂ) * tangent X t (angle X t a)) t := by
  let q := angle X t a
  have d := (h.pos_smooth b q).differentiableAt (by simp)
  have w := (h.pos_t b.le q).hasDerivAt (Iic_mem_nhds b)
  have l := d.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (h.angle_t b a))
  apply l.congr_deriv
  rw [total d w (h.pos_q b.le q)]
  simp [Complex.real_smul,q,sub_eq_add_neg]

theorem profile_smooth (r : τ<0) (b : t<0) (a : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (profile X τ)) (t,a) :=
  (Complex.ofRealCLM.contDiff.contDiffAt.comp (t,a)
    ((h.size_smooth r t b).comp (f:=Prod.fst) (t,a) contDiffAt_fst)).mul
    ((h.pos_smooth b (angle X t a)).comp (f:=lift (angle X)) (t,a) (h.lift_inverse b a).1)

theorem profile_t (r : τ<0) (b : t<0) (a : ℝ) :
    HasDerivAt (fun v => profile X τ v a)
      (tick X τ t • phaseRate (da (profile X τ) t a) (da (da (profile X τ)) t a)) t := by
  simp only [tick,da,profile]
  rw [Material.normalized_clock h.toSound b.le h.factor_pos
    (size_pos X τ t) (h.angle_a b)]
  apply ((h.size_t r b).ofReal_comp.mul (h.material_t b a)).congr_deriv
  rw [Complex.ofReal_mul,Material.chartRate]
  ring

theorem profile_regular (τ : ℝ) (b : t<0) (a : ℝ) : da (profile X τ) t a ≠ 0 := by
  rw [da,profile,(Material.spatial h.toSound b.le (h.angle_a b) a).deriv]
  exact Material.nonzero h.toSound b.le h.factor_pos (size_pos _ _ _) _

end Interior

end

/-! ## Pass from the transported angular profile to an exact material evolution -/

section
open Correction SlowHeat
variable {X : Fields} {q t u a b x : ℝ} {f g : ℝ → ℝ}
open Chart Modulation
variable {U V : ℝ → ℝ → ℝ}
variable {τ : ℝ}

open scoped Classical in
def flow (X : Fields) (τ T : ℝ) : ℝ → ℂ :=
  if T ∈ times X τ then profile X τ (back X τ T) else 0

theorem clock_mem (X : Fields) (τ : ℝ) (b : t<0) : clock X τ t ∈ times X τ :=
  ⟨t,b,rfl⟩

namespace Interior
variable (h : Interior X)
include h

theorem flow_clock (r : τ<0) (b : t<0) :
    flow X τ (clock X τ t) = profile X τ t := by
  rw [flow,if_pos (clock_mem X τ b),h.back_clock r b]

theorem flow_zero (r : τ<0) (a : ℝ) : flow X τ 0 a = pos X τ (angle X τ a) := by
  have e := h.flow_clock r r
  rw [clock_anchor] at e
  rw [e,profile,Material.curve,size_anchor,Complex.ofReal_one,one_mul]

theorem flow_smooth (r : τ<0) (b : t<0) (a : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (flow X τ)) (clock X τ t,a) := by
  obtain ⟨m,i,_⟩ := h.clock_inverse r b
  have v := h.profile_smooth r b a
  rw [← h.back_clock r b] at v
  let B (p : ℝ × ℝ) := (back X τ p.1,p.2)
  have w : ContDiffAt ℝ ∞ B (clock X τ t,a) :=
    (i.comp (f:=Prod.fst) _ contDiffAt_fst).prodMk contDiffAt_snd
  apply (v.comp (f:=B) _ w).congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (clock X τ t,a)).eventually m] with z hz
  change flow X τ z.1 z.2 = _
  rw [flow,if_pos (show z.1 ∈ times X τ from hz)]
  rfl

theorem regular (r : τ<0) : RegularOn (flow X τ) (times X τ) := by
  constructor
  · rintro _ ⟨t,b,rfl⟩ a
    exact h.flow_smooth r b a
  · rintro _ ⟨t,b,rfl⟩ a
    rw [da,h.flow_clock r b]
    exact h.profile_regular τ b a

theorem follows (r : τ<0) : Follows (flow X τ) (times X τ) := by
  rintro _ ⟨t,b,rfl⟩ a
  obtain ⟨m,_,d⟩ := h.clock_inverse r b
  have v := h.profile_t r b a
  conv at v => arg 3; rw [←h.back_clock r b]
  have w := v.scomp (clock X τ t) d
  have e : (fun u => flow X τ u a) =ᶠ[𝓝 (clock X τ t)]
      (fun v => profile X τ v a) ∘ back X τ := by
    filter_upwards [m] with u hu
    rw [flow,if_pos (show u ∈ times X τ from hu)]
    rfl
  rw [dt,e.deriv_eq,w.deriv,inv_smul_smul₀ (h.tick_pos τ t).ne']
  simp only [da,h.flow_clock r b]

theorem cyclic (r : τ<0) : Cyclic (flow X τ) := by
  intro T
  by_cases j : T ∈ times X τ
  · obtain ⟨t,b,rfl⟩ := j
    rw [h.flow_clock r b]
    obtain ⟨_,e⟩ := (h.valid.2 _ (le_of_lt b)).2.2.2
    intro a
    simp only [profile,Material.curve,h.angle_shift b,pos,e.period _]
  · rw [flow,if_neg j]
    exact fun _ => rfl

end Interior

end

end MaterialPhase

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.profile_t
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.profile_smooth
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.profile_regular
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.regular
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.follows
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.cyclic
#print axioms MigrationGeometry.Carrier.MaterialPhase.Interior.flow_zero
