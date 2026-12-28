import PhaseHullFlow.BranchDetector

/-! # Comparison of the branch integral and the bending density -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

namespace MigrationGeometry.PhaseHulls

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

def line (S : Sample P ε) (F : ℝ → ℝ) := ∫ x in 0..P,S.ρ x*F x
def spend (S : Sample P ε) := line S (fun x => |S.f x|)
def areaTest (S : Sample P ε) (F : ℝ → ℝ) (J : S.Component) :=
  line S (fun x => F (J.X x)*S.mu x)
def markTest (c : ℝ) (S : Sample P ε) (F : ℝ → ℝ) (J : S.Component) :=
  line S (fun x => F (J.X x)*(mark c (S.u x) (S.p x)*S.p x))

theorem cx (J : S.Component) : Continuous J.X :=
  continuous_iff_continuousAt.mpr fun x => (J.dx x).continuousAt
theorem ctg (J : S.Component) : Continuous J.T :=
  continuous_iff_continuousAt.mpr fun x => (J.dt x).continuousAt
theorem cnm (J : S.Component) : Continuous J.N :=
  continuous_iff_continuousAt.mpr fun x => (J.dn x).continuousAt
theorem cmu (S : Sample P ε) : Continuous S.mu :=
  ((S.cu.pow 2).div_const _).add continuous_const
theorem cmark (S : Sample P ε) (c : ℝ) : Continuous (fun x => mark c (S.u x) (S.p x)) :=
  ((gate_smooth c).continuous.comp S.cu).mul ((side_smooth c).continuous.comp S.cp)
theorem cgain (S : Sample P ε) (c : ℝ) : Continuous (fun x => gain c (S.u x)) :=
  (continuous_iff_continuousAt.mpr fun x => (gain_slope c x).continuousAt).comp S.cu

theorem area_cont (a : Continuous F) (J : S.Component) :
    Continuous (fun x => F (J.X x)*S.mu x) := (a.comp (cx J)).mul (cmu S)

theorem mark_cont (a : Continuous F) (J : S.Component) (c : ℝ) :
    Continuous (fun x => F (J.X x)*(mark c (S.u x) (S.p x)*S.p x)) :=
  (a.comp (cx J)).mul ((cmark S c).mul S.cp)

theorem line_int (S : Sample P ε) (i : Continuous f) :
    IntervalIntegrable (fun x => S.ρ x*f x) volume 0 P := (S.cr.mul i).intervalIntegrable _ _

theorem line_add (S : Sample P ε) (i : Continuous f) (j : Continuous g) :
    line S (fun x => f x+g x)=line S f+line S g := by
  simp only [line,mul_add]
  exact intervalIntegral.integral_add (line_int S i) (line_int S j)

theorem line_scale (S : Sample P ε) (k : ℝ) (f) :
    line S (fun x => k*f x)=k*line S f := by
  unfold line
  rw [←intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun x _ => mul_left_comm _ _ _

theorem line_le (S : Sample P ε) (i : Continuous f) (j : Continuous g)
    (u : ∀ x,f x≤g x) : line S f≤line S g :=
  intervalIntegral.integral_mono_on S.period.le (line_int S i) (line_int S j)
    (fun x _ => mul_le_mul_of_nonneg_left (u x) (S.speed x).le)

theorem line_nonneg (S : Sample P ε) (i : ∀ x,0≤f x) : 0≤line S f :=
  intervalIntegral.integral_nonneg S.period.le (fun x _ => mul_nonneg (S.speed x).le (i x))

theorem spend_pos (S : Sample P ε) : 0≤spend S := line_nonneg _ (fun _ => abs_nonneg _)

end

/-! ## Periodic fluxes and the linear cost of the force -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

theorem flux_zero (p : f P=f 0) (h : ∀ x,HasDerivAt f (g x) x) (j : Continuous g) :
    (∫ x in 0..P,g x)=0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
    (j.intervalIntegrable _ _),p,sub_self]

theorem line_bound (j : Continuous f) (k : Continuous g) (u : ∀ x,|f x|≤g x) :
    |line S f|≤line S g := by
  rw [abs_le]
  constructor
  · have l := line_le S (f:=fun x => -1*g x) (continuous_const.mul k) j (fun x => by
      simpa only [neg_one_mul] using (abs_le.mp (u x)).1)
    rw [line_scale,neg_one_mul] at l
    exact l
  exact line_le S j k (fun x => (abs_le.mp (u x)).2)

theorem line_const (S : Sample P ε) (d : ℝ) : line S (fun _ => d)=d*S.len := by
  rw [line,intervalIntegral.integral_mul_const,mul_comm];rfl

theorem forced_cost (S : Sample P ε) (h : 0<r) :
    spend S ≤ r*S.len+r⁻¹*S.diss := by
  have l : Continuous (fun x => S.f x^2) := S.df.continuous.pow 2
  have u : ∀ x,|S.f x|≤r+r⁻¹*S.f x^2 := by
    intro x
    field_simp
    nlinarith only [sq_nonneg (r-|S.f x|),sq_abs (S.f x),mul_nonneg h.le (abs_nonneg (S.f x))]
  have e := line_le S (g:=fun x => r+r⁻¹*S.f x^2) S.df.continuous.abs (continuous_const.add (continuous_const.mul l)) u
  rw [line_add _ (g:=fun x => r⁻¹*S.f x^2) (continuous_const (y:=r)) (continuous_const.mul l),line_const,line_scale] at e
  exact e

theorem double_cost (j : Continuous f) (u : ∀ x,|f x|≤M*(|S.f x|+ε*S.f x^2)) :
    |line S f|≤M*(spend S+ε*S.diss) := by
  have l := S.df.continuous
  have k : Continuous (fun x => |S.f x|+ε*S.f x^2) := l.abs.add (continuous_const.mul (l.pow 2))
  have v := line_bound (S:=S) (g:=fun x => M*(|S.f x|+ε*S.f x^2)) j (continuous_const.mul k) u
  rw [line_scale,line_add _ (g:=fun x => ε*S.f x^2) l.abs (continuous_const.mul (l.pow 2)),line_scale] at v
  exact v

end

/-! ## The spatial identity on a weighted arc -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

def debit (c : ℝ) (S : Sample P ε) (F : ℝ → ℝ) (J : S.Component) (x : ℝ) :=
  deriv F (J.X x)*J.T x*gain c (S.u x)*S.p x+
    F (J.X x)*gain c (S.u x)*S.f x

def oscillatory (c : ℝ) (S : Sample P ε) (F : ℝ → ℝ) (J : S.Component) (x : ℝ) :=
  F (J.X x)*(gate c (S.u x)*S.p x^2-gain c (S.u x)*S.u x^3/2)

theorem debit_ct (c : ℝ) (J : S.Component) (i : ContDiff ℝ ∞ F) :
    Continuous (debit c S F J) :=
  (((((i.continuous_deriv (by simp)).comp (cx J)).mul (ctg J)).mul (cgain S c)).mul S.cp).add
    (((i.continuous.comp (cx J)).mul (cgain S c)).mul S.df.continuous)

theorem oscillatory_ct (c : ℝ) (J : S.Component) (i : Continuous F) :
    Continuous (oscillatory c S F J) :=
  (i.comp (cx J)).mul ((((gate_smooth c).continuous.comp S.cu).mul (S.cp.pow 2)).sub
    (((cgain S c).mul (S.cu.pow 3)).div_const _))

theorem virial (c : ℝ) (J : S.Component) (i : ContDiff ℝ ∞ F) :
    line S (oscillatory c S F J) + ε*line S (debit c S F J) = 0 := by
  have u := oscillatory_ct c J i.continuous
  have v : Continuous (fun x => ε*debit c S F J x) := continuous_const.mul (debit_ct c J i)
  rw [←line_scale,←line_add S u v]
  unfold line
  let f := fun x => ε*(F (J.X x)*gain c (S.u x)*S.p x)
  have z : f P=f 0 := by
    have d : Function.Periodic f P := by
      intro x
      unfold f
      rw [J.bx x,S.pu x,S.pp x]
    simpa only [zero_add] using d 0
  apply flux_zero z _ (S.cr.mul (u.add v))
  intro x
  have d := ((i.differentiable (by simp) (J.X x)).hasDerivAt.comp x (J.dx x))
  apply (((d.mul ((gain_slope _ _).comp x (S.du x))).mul (S.dp x)).const_mul ε).congr_deriv
  have y := S.high
  simp only [Pi.mul_apply,Pi.add_apply,Function.comp_apply,oscillatory,debit,bend]
  field_simp
  ring

end

/-! ## Relating the branch integral to the bending measure -/

section
open LengthGrowth LengthGrowth.LongChords LengthGrowth.LongChords.Phase LengthGrowth.LongChords.Phase.Time

variable {P a b s t x y c d k D₀ M β u v w r ε h C K L : ℝ}
    {G : Set ℝ} {D N f g l q : ℝ → ℝ} {X Y U V W : ℝ → ℝ → ℝ}
variable {Z : ℝ → Slice P} {z : Slice P} {A B : ℝ}

open Recovery Recovery.Material Recovery.Material.Balance
variable {T H : ℝ} {k₁ : ℕ → ℝ} {ps : ∀ n,Flow T (k₁ n) M}
    {τ m₁ ρ : ℝ → ℝ} {W₁ W₂ : ℝ → (ℝ → ℝ) → ℝ}

open Recovery.Material.Label Recovery.Material.Label.Geometry Recovery.Material.Dissipation
variable {u₁ : Batch ps c C} {ν : ℝ → Field → ℝ}

open ActualFlow ActualFlow.ForwardImmersion Recovery.Frenet
variable {p : Flow T K M} {J : Projection} {F R : ℝ → ℝ} {δ : ℝ}

variable {S : Sample P ε} {D₁ : S.Component}

theorem area_charge (h : S.Bounds c K) (J : S.Component)
    (i : ContDiff ℝ ∞ F) (j : ∀ x,0≤F x) :
    threshold c * areaTest S F J ≤
      (1+K)*((1+K)*markTest c S F J + ε*line S (debit c S F J)) := by
  have r : 0≤threshold c := by unfold threshold;positivity
  have H := h.large
  have L : 0≤1+K := by linarith
  have A : areaTest S F J ≤ (1+K)*line S (fun x => F (J.X x)) := by
    rw [areaTest,←line_scale]
    apply line_le S (area_cont i.continuous J) (continuous_const.mul (i.continuous.comp (cx J)))
    intro x
    simp only [Pi.mul_apply,Function.comp_apply,mul_comm (1+K)]
    exact mul_le_mul_of_nonneg_left (show S.mu x≤1+K by
      unfold Sample.mu
      linarith only [h.bend x,pow_le_one₀ S.high.le h.small (n:=2)]) (j _)
  have B : threshold c *line S (fun x => F (J.X x)) +line S (oscillatory c S F J) ≤
      (1+K)*markTest c S F J := by
    have y : Continuous (fun x => threshold c *F (J.X x)) :=
      continuous_const.mul (i.continuous.comp (cx J))
    rw [←line_scale,←line_add S y (oscillatory_ct c J i.continuous),markTest,←line_scale]
    apply line_le _ (y.add (oscillatory_ct c J i.continuous)) (continuous_const.mul
      (mark_cont i.continuous J c))
    intro x
    have w := detector_control h.positive h.normal (h.stress x) (h.momentum x)
    simp only [oscillatory,Pi.add_apply,Pi.mul_apply]
    linarith only [mul_le_mul_of_nonneg_left w (j (J.X x))]
  have D := virial c J i
  have y := mul_le_mul_of_nonneg_left (show threshold c * line S (fun x => F (J.X x)) ≤
      (1+K)*markTest c S F J + ε*line S (debit c S F J) by linarith only [B,D]) L
  linarith only [y,mul_le_mul_of_nonneg_left A r]

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.line_le
#print axioms MigrationGeometry.PhaseHulls.spend_pos
#print axioms MigrationGeometry.PhaseHulls.forced_cost
#print axioms MigrationGeometry.PhaseHulls.double_cost
#print axioms MigrationGeometry.PhaseHulls.virial
#print axioms MigrationGeometry.PhaseHulls.area_charge
