import Migration.Carrier.AffineCell.TwoDrifts

/-! # Oriented reparameterization and a removable time seam on an affine cell -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace AffineCell

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

variable {η : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ}

/-- An oriented change of label of degree one. No closure condition
on the spatial curve is needed. -/
structure Chart (f : ℝ → ℝ) : Prop where
  diff : Differentiable ℝ f
  pos : ∀ x, 0 < deriv f x
  degree : ∀ x, f (x+2*π) = f x + 2*π

variable (k : Chart f)
include k

theorem Chart.comp (d : Chart g) : Chart (f ∘ g) := by
  refine ⟨k.diff.comp d.diff,fun x => ?_,fun x => ?_⟩
  · rw [((k.diff _).hasDerivAt.comp x (d.diff x).hasDerivAt).deriv]
    exact mul_pos (k.pos _) (d.pos _)
  rw [Function.comp_apply,d.degree,k.degree,Function.comp_apply]

theorem Chart.inverse :
    ∃ g : ℝ → ℝ, (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧ Differentiable ℝ g := by
  let e := (strictMono_of_deriv_pos k.pos).orderIsoOfSurjective f
    (onto_lift k.diff.continuous k.degree)
  refine ⟨e.symm,e.symm_apply_apply,e.apply_symm_apply,fun y => ?_⟩
  exact (HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
    (k.diff _).hasDerivAt (k.pos _).ne' (Eventually.of_forall e.apply_symm_apply)).differentiableAt

theorem Chart.chain (F : ℝ → E) (x : ℝ) :
    deriv (F ∘ f) x = deriv f x • deriv F (f x) := by
  by_cases c : DifferentiableAt ℝ F (f x)
  · exact (c.hasDerivAt.scomp x (k.diff x).hasDerivAt).deriv
  obtain ⟨g,l,r,d⟩ := k.inverse
  have y : ¬ DifferentiableAt ℝ (F ∘ f) x := by
    intro h
    have u : DifferentiableAt ℝ (F ∘ f) (g (f x)) := by rw [l]; exact h
    have e : (F ∘ f) ∘ g = F := funext fun t => congrArg F (r t)
    apply c
    rw [← e]
    exact u.comp _ (d _)
  rw [deriv_zero_of_not_differentiableAt y,deriv_zero_of_not_differentiableAt c,smul_zero]

theorem Chart.speed (γ : ℝ → ℂ) (x : ℝ) :
    Flow.speed (γ ∘ f) x = deriv f x * Flow.speed γ (f x) := by
  rw [Flow.speed,Flow.speed,k.chain,norm_smul,Real.norm_eq_abs,abs_of_pos (k.pos _)]

theorem Chart.arc (γ : ℝ → ℂ) (F : ℝ → E) :
    Flow.arcDerivative (γ ∘ f) (F ∘ f) = Flow.arcDerivative γ F ∘ f := by
  funext x
  rw [Function.comp_apply,Flow.arcDerivative,Flow.arcDerivative,k.chain,k.speed,smul_smul,
    mul_inv_rev, mul_assoc,inv_mul_cancel₀ (k.pos x).ne',mul_one]

theorem Chart.tangent (γ : ℝ → ℂ) :
    Flow.tangent (γ ∘ f) = Flow.tangent γ ∘ f := k.arc γ γ

theorem Chart.normal (γ : ℝ → ℂ) :
    Flow.normal (γ ∘ f) = Flow.normal γ ∘ f := by
  funext x
  rw [Flow.normal,k.tangent]
  rfl

theorem Chart.bend (γ : ℝ → ℂ) :
    Flow.curvature (γ ∘ f) = Flow.curvature γ ∘ f := by
  funext x
  rw [bend_intrinsic,k.tangent,k.arc,Function.comp_apply,Function.comp_apply,
    Function.comp_apply,bend_intrinsic]

theorem Chart.force (γ : ℝ → ℂ) : Flow.force (γ ∘ f) = Flow.force γ ∘ f := by
  funext x
  rw [Flow.force,Flow.curvatureSecond,Flow.curvatureGradient,k.bend,k.arc,k.arc]
  rfl

theorem Chart.regular (d : ∀ x, deriv γ x ≠ 0) (x : ℝ) :
    deriv (γ ∘ f) x ≠ 0 := by
  rw [k.chain]
  exact smul_ne_zero (k.pos x).ne' (d _)

omit k in
theorem Labels.chart (l : Labels v q) (t : ℝ) : Chart (q t) :=
  ⟨fun x => ((l.space 1).d t x).differentiableAt,l.pos t,l.shift t⟩

end

/-! ## Normal projection and vector velocity along moving labels -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

variable {η : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ}

theorem follow {s : ℝ}
    (c : ContDiffAt ℝ ∞ (Function.uncurry W) (t,f t)) (d : HasDerivAt f s t) :
    HasDerivAt (fun z => W z (f z)) (timeVector W t (f t) + s • deriv (W t) (f t)) t := by
  have p := (c.differentiableAt (by simp)).hasFDerivAt
  have l := p.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (f t)))
  have r := p.comp_hasDerivAt (f t) ((hasDerivAt_const (f t) t).prodMk (hasDerivAt_id' (f t)))
  apply (p.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk d)).congr_deriv
  rw [show ((1:ℝ),s) = (1,0) + s • ((0:ℝ),(1:ℝ)) by ext <;> simp,
    map_add,map_smul]
  exact congrArg₂ (· + ·) l.deriv.symm (congrArg (s • ·) r.deriv.symm)

def normalVector (γ : ℝ → ℂ) (x : ℝ) := -Flow.force γ x • Flow.normal γ x

theorem follow_normal (c : ∀ x, ContDiffAt ℝ ∞ (Function.uncurry V) (t,x))
    (k : Chart (q t)) (r : ∀ x, deriv (V t) x ≠ 0) (e : ∀ x, normalDefect V t x = 0)
    (x : ℝ) (d : DifferentiableAt ℝ (fun s => q s x) t) :
    normalDefect (fun s => V s ∘ q s) t x = 0 := by
  let y := q t x
  have m := follow (f:=fun s => q s x) (c y) d.hasDerivAt
  have a : inner ℝ (Flow.normal (V t) y) (deriv (V t) y) = 0 := by
    rw [tangent_scale (r y),real_inner_smul_right,Flow.normal,normal_pair,
      Complex.conj_mul',Flow.tangent_unit r,Complex.ofReal_one,one_pow,Complex.one_im,mul_zero]
  change defect (V t ∘ q t) x (deriv (fun s => V s (q s x)) t) = _
  rw [defect,m.deriv,k.normal,k.force,Function.comp_apply,Function.comp_apply,
    inner_add_right,real_inner_smul_right,a,mul_zero,add_zero]
  exact e y

theorem follow_pure (c : ∀ x, ContDiffAt ℝ ∞ (Function.uncurry V) (t,x))
    (k : Chart (q t)) (d : ∀ x, HasDerivAt (fun s => q s x) (v t (q t x)) t)
    (e : ∀ x, timeVector V t x + v t x • deriv (V t) x = normalVector (V t) x) (x : ℝ) :
    HasDerivAt (fun s => (V s ∘ q s) x) (normalVector (V t ∘ q t) x) t := by
  apply (follow (f:=fun s => q s x) (c _) (d x)).congr_deriv
  rw [e,normalVector,normalVector,k.force,k.normal]
  rfl

end

/-! ## A single point missing from the time equation is removable -/

section
open RestartDuhamel RestartDuhamel.PhysicalModes RestartDuhamel.GeometricRate
  RestartDuhamel.AngleRecovery
variable {r t P D a x y s : ℝ} {f g : ℝ → ℝ} {θ ψ : ℝ → ℝ → ℝ} {j : ℕ}

open Smoothing
variable {V Z : ℝ → ℝ → ℂ} {z : ℂ} {u v : ℝ → ℝ → ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : ℝ → ℝ → E}

variable {A : Slice} {γ : ℝ → ℂ}
open Modulation


open ArcGauge NormalFlow
variable {b : ℝ} {q w p : ℝ → ℝ → ℝ} {i : ℕ}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {G : ℝ → ℝ → F}

variable {η : ℝ → ℂ} {X Y : ℝ → ℝ → ℂ}

theorem vector_rows (h : Rows a b j V) (d : ∀ t ∈ Ioo a b, ∀ x, deriv (V t) x ≠ 0) :
    Rows a b j (fun t => normalVector (V t)) := by
  have v : Rows a b j (fun t => Flow.speed (V t)) :=
    h.partial.map norm fun _ p x => contDiffAt_id.norm ℝ (d _ p x)
  have w := v.inv (fun _ p x => norm_ne_zero_iff.mpr (d _ p x))
  have m : Rows a b j (fun t => Flow.tangent (V t)) := w.smul h.partial
  have n : Rows a b j (fun t => Flow.normal (V t)) :=
    m.map (fun z => Complex.I*z) fun _ _ _ => contDiffAt_const.mul contDiffAt_id
  have c : Rows a b j (fun t => Flow.curvature (V t)) :=
    (n.dot (w.smul m.partial)).congr fun _ _ _ => curvature_inner _ _
  have k : Rows a b j (fun t => Flow.curvatureSecond (V t)) :=
    w.smul (w.smul c.partial).partial
  exact (row_neg (k.add ((c.pow 3).div_const 2))).smul n

theorem close_time [CompleteSpace E] {g f : ℝ → E}
    (h : Continuous f) (c : Continuous g) (m : ∀ t : ℝ, t ≠ 0 → HasDerivAt f (g t) t)
    (t : ℝ) : HasDerivAt f (g t) t := by
  have y (s : ℝ) : (∫ x in (0:ℝ)..s, g x) = f s - f 0 := by
    rcases le_total 0 s with i|i
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le i h.continuousOn
        (fun _ l => m _ l.1.ne') (c.intervalIntegrable _ _)
    rw [intervalIntegral.integral_symm,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f:=f) i h.continuousOn (fun _ l => m _ l.2.ne) (c.intervalIntegrable _ _),neg_sub]
  apply ((c.integral_hasStrictDerivAt 0 t).hasDerivAt.add_const (f 0)).congr_of_eventuallyEq
  exact Eventually.of_forall fun s => by simp only [y,sub_add_cancel]

theorem pure_smooth (k : ∀ i, SpaceOrder i V) (d : ∀ t x, deriv (V t) x ≠ 0)
    (e : ∀ t : ℝ, t ≠ 0 → ∀ x, HasDerivAt (fun s => V s x) (normalVector (V t) x) t) :
    ContDiff ℝ ∞ (Function.uncurry V) ∧
      ∀ t x, HasDerivAt (fun s => V s x) (normalVector (V t) x) t := by
  have v (a b : ℝ) : Rows a b 0 V := start_rows (fun _ _ _ _ => k _ _ _)
  have c := (orders_of_rows (fun a b =>
    vector_rows (v a b) (fun t _ => d t)) 0).cont
  have u (t x : ℝ) : HasDerivAt (fun s => V s x) (normalVector (V t) x) t :=
    close_time ((k 0).cont.comp (f:=fun s => (s,x)) (continuous_id.prodMk continuous_const))
      (c.comp (f:=fun s => (s,x)) (continuous_id.prodMk continuous_const))
      (fun t p => e t p x) t
  have r (a b : ℝ) (j : ℕ) : Rows a b j V := by
    induction j with
    | zero => exact v a b
    | succ j ih => exact ih.gain (vector_rows ih (fun t _ => d t)) fun t _ => u t
  exact ⟨contDiff_iff_contDiffAt.mpr fun z =>
    Rows.finish (r (z.1-1) (z.1+1)) ⟨sub_one_lt _,lt_add_one _⟩ z.2,u⟩

end

end AffineCell

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.AffineCell.Chart.arc
#print axioms MigrationGeometry.Carrier.AffineCell.Chart.bend
#print axioms MigrationGeometry.Carrier.AffineCell.Chart.force
#print axioms MigrationGeometry.Carrier.AffineCell.Labels.chart
#print axioms MigrationGeometry.Carrier.AffineCell.follow
#print axioms MigrationGeometry.Carrier.AffineCell.follow_normal
#print axioms MigrationGeometry.Carrier.AffineCell.follow_pure
#print axioms MigrationGeometry.Carrier.AffineCell.vector_rows
#print axioms MigrationGeometry.Carrier.AffineCell.close_time
#print axioms MigrationGeometry.Carrier.AffineCell.pure_smooth
