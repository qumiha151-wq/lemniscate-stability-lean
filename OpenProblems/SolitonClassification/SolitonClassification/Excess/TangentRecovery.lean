import SolitonClassification.Excess.WindowDetection
import SolitonClassification.Limits.DirectionChoice

/-! # Recovery of tangent direction from vanishing local loss -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x b κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Local
open Radius

variable {y : ℕ → ℝ} {V : ℕ → ℂ}


namespace Test
variable (f : Test P y E δ)
include f

variable (a : Convergence (field P y) Y W)
include a

theorem normal_vector (h : ∀ᶠ v in 𝓝 0, W v=0) :
    Tendsto (fun q => ((field P y q.1).F q.2:ℂ)*Complex.I*(field P y q.1).T q.2)
      (focus 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_mul,Complex.norm_I,Motion.unit,mul_one]
  simpa only [Complex.ofReal_zero,norm_zero] using (f.no_force a h).ofReal.norm

theorem tangent_line (h : ∀ᶠ v in 𝓝 0, W v=0) (g : 0<‖Y 0‖) :
    Tendsto (fun q => (field P y q.1).T q.2 ^ 2)
      (focus 0) (𝓝 (axis Y 0 ^ 2)) := by
  let Z (q : ℕ × ℝ) := (field P y q.1).D*(field P y q.1).Y q.2
  have t : Tendsto Z (focus 0) (𝓝 (Y 0)) := by
    simpa only [one_mul,Z,focus,Function.comp_apply] using ((a.gen.comp (tendsto_fst (g:=𝓝 0))).mul (a.pos 0))
  have j : conj (Y 0) ≠ 0 := by simpa using norm_pos_iff.mp g
  have c : Tendsto (fun q => conj (Z q)) (focus 0) (𝓝 (conj (Y 0))) :=
    (Complex.continuous_conj.tendsto _).comp t
  have b := ((((f.normal_vector a h).mul_const 2).add t).div c j)
  have i : Y 0/conj (Y 0)=axis Y 0^2 := by
    rw [axis,div_pow,←Complex.mul_conj',sq (Y 0)]
    exact (mul_div_mul_left _ _ (norm_pos_iff.mp g)).symm
  rw [zero_mul,zero_add,i] at b
  apply b.congr'
  filter_upwards [c.eventually_ne j] with q q0
  simp only [Pi.div_apply]
  rw [(field P y q.1).project,div_mul_cancel₀ _ (two_ne_zero : (2:ℂ)≠0)]
  change ((field P y q.1).T q.2^2*conj (Z q)-Z q+Z q)/conj (Z q)=_
  rw [sub_add_cancel,mul_div_cancel_right₀ _ q0]

end Test
end Local

end

/-! ## The oriented limit of the observed tangent -/

section

variable {e s t x b κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Local
open Radius

variable {y : ℕ → ℝ} {V : ℕ → ℂ}


theorem direction {Z : ℕ → Motion} {L : ℂ} (a : Convergence Z Y W)
    (b : Tendsto (fun v => (Z v.1).T v.2 ^ 2) (focus 0) (𝓝 L))
    (t : Tendsto (fun n => (Z n).T 0) atTop (𝓝 F)) :
    HasDerivAt Y F 0 := by
  have u : ‖F‖=1 := by
    have i := t.norm
    simp only [Motion.unit] at i
    exact tendsto_nhds_unique i tendsto_const_nhds
  have k := b.comp (at_focus 0)
  simp only [Function.comp_def] at k
  have l := tendsto_nhds_unique (t.pow 2) k
  refine derivative_limit (x:=0) (v:=F) (F:=Y) (f:=fun n => (Z n).Y) (fun t => a.point t)
    (u:=fun v => (Z v.1).T v.2) (Eventually.of_forall fun v =>
      (Z v.1).dY v.2) ?_
  refine lift_direction (f:=fun n => (Z n).T) (fun n => (Z n).T_c) u t ?_
  rw [l]
  exact b
end Local

end

/-! ## Unit speed forces vanishing limiting stress -/

section

variable {e s t x b κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Local
open Radius

variable {y : ℕ → ℝ} {V : ℕ → ℂ}


namespace Test
variable (f : Test P y E δ)
include f

variable (a : Convergence (field P y) Y W)
include a

theorem line (i : |t|≤δ) : Y t=Y 0+(t:ℂ)*E := by
  have h := tendsto_nhds_unique ((a.point t).sub (a.point 0)) (f.straight t i)
  rw [add_comm,←h,sub_add_cancel]

theorem slope (i : |t|<δ) : HasDerivAt Y E t := by
  have g : HasDerivAt (fun s : ℝ => Y 0+(s:ℂ)*E) E t := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,one_mul] using
      ((Complex.ofRealCLM.hasDerivAt (x:=t)).mul_const E).const_add (Y 0)
  apply g.congr_of_eventuallyEq
  filter_upwards [(continuousAt_id.abs.eventually_lt_const i)] with s j
  exact f.line a j.le

theorem vanish : ∀ᶠ t in 𝓝 (0:ℝ), W t=0 := by
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) f.positive] with t j
  have i := Metric.mem_ball.mp j
  rw [Real.dist_eq,sub_zero] at i
  by_contra k
  have v := norm_pos_iff.mpr k
  have l := congrArg norm ((f.slope a i).unique (a.velocity v))
  rw [f.unit,norm_mul,axis_unit v,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos γ_pos] at l
  exact gamma_lt_one.ne l.symm

theorem full : ‖Y 0‖=1 := by
  have g := (a.value 0).norm
  rw [f.vanish a |>.self_of_nhds,norm_zero] at g
  refine tendsto_nhds_unique (a.point 0).norm (tendsto_const_nhds.congr' ?_)
  filter_upwards [a.fast.eventually_gt_atTop 1,g.eventually_lt_const zero_lt_one] with n i j
  have u : 1<width (P n) (y n) := by
    change 1<width (P n) (y n)^2 at i
    nlinarith only [i,one_le (P n) (y n)]
  exact ((either u).resolve_right j.ne).symm
end Test
end Local

end

/-! ## Absence of tangent spikes at arbitrary moving centers -/

section

variable {e s t x b κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

variable {E F : ℂ} {Y W : ℝ → ℂ} {φ : ℕ → ℕ}

namespace Local
open Radius

variable {y : ℕ → ℝ} {V : ℕ → ℂ}


namespace Test
variable (f : Test P y E δ)
include f

theorem identify (a : Convergence (field P y) Y W) (h : Tendsto (fun n =>
    (field P y n).T 0) atTop (𝓝 F)) : F=E := by
  have k := f.tangent_line a (f.vanish a) (by rw [f.full a];norm_num)
  exact (direction a k h).unique (f.slope a (by rw [abs_zero];exact f.positive))

theorem tangent : Tendsto (fun n => (P n).T (y n)) atTop (𝓝 E) := by
  rw [Metric.tendsto_nhds]
  intro ε l
  by_contra c
  rw [not_eventually] at c
  obtain ⟨u,hu,r⟩ := frequently_iff_seq_forall.mp (f.starts.and_frequently c)
  let Q := P ∘ u
  let v := y ∘ u
  have g : Test Q v E δ := f.reindex hu
  have b : ∀ n, ε ≤ dist ((Q n).T (v n)) E := fun n => le_of_not_gt (r n).2
  have o : ∀ n, Spiral.Start (field Q v n) := fun n => (r n).1
  obtain ⟨j,hj,Y,W,h⟩ := Spiral.open_compact o g.gen (g.escape l b)
  obtain ⟨F,_,i,hi,t⟩ := (isCompact_sphere (0:ℂ) 1).tendsto_subseq
    (x:=fun n => (field Q v (j n)).T 0) (by
      intro n
      rw [Metric.mem_sphere,dist_zero_right,Motion.unit])
  have w := hj.tendsto_atTop.comp hi.tendsto_atTop
  have a : Convergence (field (Q ∘ (j ∘ i)) (v ∘ (j ∘ i))) Y W := h.reindex hi.tendsto_atTop
  have k : F=E := (g.reindex w).identify a t
  rw [k] at t
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp t ε l).exists
  exact (b (j (i n))).not_gt (by rw [←speed_zero];exact hn)

end Test
end Local

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Local.Test.normal_vector
#print axioms ClosedSimilarity.Limits.Excess.Local.Test.tangent_line
#print axioms ClosedSimilarity.Limits.Excess.Local.direction
#print axioms ClosedSimilarity.Limits.Excess.Local.Test.vanish
#print axioms ClosedSimilarity.Limits.Excess.Local.Test.full
#print axioms ClosedSimilarity.Limits.Excess.Local.Test.tangent
