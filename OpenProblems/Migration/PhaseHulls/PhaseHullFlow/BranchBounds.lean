import PhaseHullFlow.BranchFlux

/-! # Uniform bounds for the coefficients on the actual annulus -/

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

namespace Detector

abbrev Cell := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ

def pack (J : S.Component) (x : ℝ) : Cell := (ε,S.u x,S.p x,J.T x,J.N x,J.X x)

theorem pack_ct (J : S.Component) : Continuous (pack J) :=
  continuous_const.prodMk (S.cu.prodMk (S.cp.prodMk
    ((ctg J).prodMk ((cnm J).prodMk (cx J)))))

theorem pack_mem (h : S.Bounds c K) (J : S.Component) (v : ∀ x,|J.X x|≤d) (x) :
    pack J x ∈ Metric.closedBall (0 : Cell) (K+|d|) := by
  rw [Metric.mem_closedBall,dist_zero_right]
  have a := h.large
  have u := S.high
  simp only [pack,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_of_pos u]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.small,h.height x,h.momentum x,J.normT x,J.normN x,v x,a,
      abs_nonneg d,le_abs_self d]

def stage (c : ℝ) (F : ℝ → ℝ) (z : Cell) :=
  single c F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2
def high (c : ℝ) (F : ℝ → ℝ) (z : Cell) :=
  double c F z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.2
def edge (F : ℝ → ℝ) (z : Cell) :=
  coeffE F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2
def extra (c : ℝ) (F : ℝ → ℝ) (z : Cell) :=
  deriv F z.2.2.2.2.2*z.2.2.2.1*gain c z.2.1*z.2.2.1
def fixed (c : ℝ) (F : ℝ → ℝ) (z : Cell) :=
  F z.2.2.2.2.2*gain c z.2.1

theorem coefficients (i : ContDiff ℝ ∞ F) (c : ℝ) :
    Continuous (stage c F) ∧ Continuous (high c F) ∧ Continuous (edge F) ∧
    Continuous (extra c F) ∧ Continuous (fixed c F) := by
  have c₀ := i.continuous
  have c₁ := (smooth_d i).continuous
  have c₂ := (smooth_d (smooth_d i)).continuous
  have c₃ := (smooth_d (smooth_d (smooth_d i))).continuous
  have d₀ := (gate_smooth c).continuous
  have d₁ := (smooth_d (gate_smooth c)).continuous
  have d₂ := (smooth_d (smooth_d (gate_smooth c))).continuous
  have a := (side_smooth c).continuous
  have b : Continuous (gain c) := continuous_iff_continuousAt.mpr fun x => (gain_slope c x).continuousAt
  unfold stage high edge extra fixed single double coeffE mark markU markUU
  exact ⟨by fun_prop,by fun_prop,by fun_prop,by fun_prop,by fun_prop⟩
end Detector

end

/-! ## One uniform bound for the spatial and temporal errors -/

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

namespace Detector

structure Cap (K d c M : ℝ) (F : ℝ → ℝ) : Prop where
  pos : 1≤M
  single : ∀ z∈Metric.closedBall (0:Cell) (K+|d|), |stage c F z|≤M
  double : ∀ z∈Metric.closedBall (0:Cell) (K+|d|), |high c F z|≤M
  energy : ∀ z∈Metric.closedBall (0:Cell) (K+|d|), |edge F z|≤M
  base : ∀ z∈Metric.closedBall (0:Cell) (K+|d|), |extra c F z|≤M
  error : ∀ z∈Metric.closedBall (0:Cell) (K+|d|), |fixed c F z|≤M

theorem make_cap (i : ContDiff ℝ ∞ F) (K d c : ℝ) : ∃ M,Cap K d c M F := by
  obtain ⟨a,b,g,h,k⟩ := coefficients i c
  have t := isCompact_closedBall (0:Cell) (K+|d|)
  have q := a.abs.add (b.abs.add (g.abs.add (h.abs.add k.abs)))
  obtain ⟨y,w⟩ := t.exists_bound_of_continuousOn q.continuousOn
  refine ⟨1+|y|,le_add_of_nonneg_right (abs_nonneg _),?_,?_,?_,?_,?_⟩
  all_goals
    intro z r
    have m := w _ r
    simp only [Real.norm_eq_abs,Pi.add_apply] at m
    linarith only [(le_abs_self _).trans m,le_abs_self y,
      abs_nonneg (stage c F z),abs_nonneg (high c F z),abs_nonneg (edge F z),
      abs_nonneg (extra c F z),abs_nonneg (fixed c F z)]

theorem netJ_ct (c : ℝ) (i : ContDiff ℝ ∞ F) (J : S.Component) :
    Continuous (netJ c F J) := by
  obtain ⟨a,b,_⟩ := coefficients i c
  have u := S.df.continuous
  exact u.mul ((a.comp (pack_ct J)).add ((continuous_const.mul u).mul (b.comp (pack_ct J))))

theorem netE_ct (i : ContDiff ℝ ∞ F) (J : S.Component) : Continuous (netE F J) :=
  (S.df.continuous.mul ((coefficients i 0).2.2.1.comp (pack_ct J))).sub
    ((i.continuous.comp (cx J)).mul (S.df.continuous.pow 2))
end Detector

end

/-! ## Rate bounds free of spatial derivatives of the force -/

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

namespace Detector

theorem Cap.branch (i : Cap K d c M F) (q : ContDiff ℝ ∞ F) (h : S.Bounds c K)
    (J : S.Component) (b : ∀ x,|J.X x|≤d) :
    |line S (netJ c F J)| ≤ M*(spend S+ε*S.diss) := by
  apply double_cost (netJ_ct c q J)
  intro x
  have z := pack_mem h J b x
  have a := i.single _ z
  have e := i.double _ z
  have k := S.high
  change |S.f x*(stage c F (pack J x)+ε*S.f x*high c F (pack J x))|≤_
  rw [abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _))
  rw [abs_mul,abs_mul,abs_of_pos k]
  have v := mul_le_mul_of_nonneg_left a (abs_nonneg (S.f x))
  have w := mul_le_mul_of_nonneg_left e (mul_nonneg k.le (sq_nonneg (S.f x)))
  rw [←sq_abs (S.f x)] at w
  rw [←sq_abs (S.f x)]
  linarith only [v,w]

theorem Cap.bending (i : Cap K d c M F) (q : ContDiff ℝ ∞ F) (u : ∀ x,0≤F x)
    (h : S.Bounds c K) (J : S.Component) (b : ∀ x,|J.X x|≤d) :
    line S (netE F J) ≤ M*spend S := by
  rw [spend,←line_scale]
  apply line_le _ (netE_ct q J) (continuous_const.mul S.df.continuous.abs)
  intro x
  have y := i.energy _ (pack_mem h J b x)
  refine le_trans (sub_le_self _ (mul_nonneg (u _) (sq_nonneg _))) ?_
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left y (abs_nonneg _)).trans_eq (mul_comm _ _)

theorem Cap.spatial (i : Cap K d c M F) (q : ContDiff ℝ ∞ F)
    (h : S.Bounds c K) (J : S.Component) (b : ∀ x,|J.X x|≤d) :
    line S (debit c S F J) ≤ M*(K+spend S) := by
  have m := zero_le_one.trans i.pos
  apply le_trans (b:=line S (fun x => M*(1+|S.f x|)))
  · apply line_le S (debit_ct _ J q)
      (continuous_const.mul (continuous_const.add S.df.continuous.abs))
    intro x
    have r := pack_mem h J b x
    have z := (le_abs_self _).trans (i.base _ r)
    have y := mul_le_mul_of_nonneg_right (i.error _ r) (abs_nonneg (S.f x))
    change extra c F (pack J x)+fixed c F (pack J x)*S.f x≤M*(1+|S.f x|)
    rw [mul_add,mul_one]
    exact add_le_add z ((le_abs_self _).trans (by rw [abs_mul];exact y))
  rw [line_scale,line_add _ (continuous_const (y:=(1:ℝ))) S.df.continuous.abs,
    line_const,one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left h.len _) m
end Detector

end

end MigrationGeometry.PhaseHulls

#print axioms MigrationGeometry.PhaseHulls.Detector.coefficients
#print axioms MigrationGeometry.PhaseHulls.Detector.make_cap
#print axioms MigrationGeometry.PhaseHulls.Detector.netJ_ct
#print axioms MigrationGeometry.PhaseHulls.Detector.netE_ct
#print axioms MigrationGeometry.PhaseHulls.Detector.Cap.branch
#print axioms MigrationGeometry.PhaseHulls.Detector.Cap.bending
#print axioms MigrationGeometry.PhaseHulls.Detector.Cap.spatial
