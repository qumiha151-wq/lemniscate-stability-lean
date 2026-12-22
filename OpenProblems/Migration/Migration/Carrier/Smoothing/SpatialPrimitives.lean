import Migration.Carrier.Smoothing.PositiveTimeSpace

/-! # Joint regularity of space derivatives and spatial primitives -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace Smoothing

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}

variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P × ℝ → E}

omit [ProperSpace P] in
theorem param_derivative (h : ContDiff ℝ (j+1 : ℕ) F) : ContDiff ℝ j (paramD F) := by
  rw [Nat.cast_succ,contDiff_succ_iff_fderiv] at h
  exact h.2.2.clm_comp contDiff_const

omit [ProperSpace P] in
theorem in_param (h : ContDiff ℝ (j+1 : ℕ) F) (x : P) (t : ℝ) :
    HasFDerivAt (fun z => F (z,t)) (paramD F (x,t)) x := by
  have a := (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x)
  exact ((h.differentiable (by simp)) (x,t)).hasFDerivAt.comp x a

theorem average_diff (h : ContDiff ℝ (j+1 : ℕ) F) (x : P) :
    HasFDerivAt (unitAvg F) (unitAvg (paramD F) x) x := by
  have b := (param_derivative h).continuous
  obtain ⟨C,j⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn b.continuousOn
  have c (y : P) : Continuous (fun t => F (y,t)) :=
    h.continuous.comp (continuous_const.prodMk continuous_id)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t => F (y,t)) (F' := fun y t => paramD F (y,t))
    (bound := fun _ => C) (μ := volume.restrict (Icc (0:ℝ) 1))
    (Metric.closedBall_mem_nhds x zero_lt_one)
  · exact Filter.Eventually.of_forall fun y => (c y).aestronglyMeasurable
  · exact (c x).integrableOn_Icc
  · exact (b.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht y hy => j (y,t) ⟨hy,ht⟩
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun t y _ => in_param h y t

theorem finite_average (h : ContDiff ℝ j F) : ContDiff ℝ j (unitAvg F) := by
  induction j generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    simpa only [show unitAvg F = fun x => ∫ t in (0:ℝ)..1, F (x,t) from
      funext (unitAvg_interval F)] using fixed_continuous h.continuous zero_le_one
  | succ j ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (average_diff h x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (unitAvg F) = unitAvg (paramD F) from
      funext fun x => (average_diff h x).fderiv]
    exact ih (param_derivative h)

theorem finite_integral (h : ContDiff ℝ j F) {u v : P → ℝ}
    (c : ContDiff ℝ j u) (d : ContDiff ℝ j v) :
    ContDiff ℝ j (fun p => ∫ x in u p..v p, F (p,x)) := by
  let G (z : P × ℝ) := F (z.1,(v z.1-u z.1)*z.2+u z.1)
  have p : ContDiff ℝ j G :=
    h.comp (contDiff_fst.prodMk ((((d.sub c).comp contDiff_fst).mul contDiff_snd).add
      (c.comp contDiff_fst)))
  convert (d.sub c).smul (finite_average p) using 1
  funext z
  rw [Pi.smul_apply',unitAvg_interval]
  exact affine_integral (fun x => F (z,x)) (u z) (v z)

end

/-! ## A joint regularity class for arbitrarily many spatial derivatives -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}


open Departure
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℝ → ℝ → E} {u : ℝ → ℝ → F} {z : Parameters}

/-- The first coordinate of the auxiliary strip is space. -/
def strip (a b : ℝ) : Set Parameters := univ ×ˢ Ioo a b

theorem open_strip : IsOpen (strip a b) := isOpen_univ.prod isOpen_Ioo

def rowsOf (f : ℝ → ℝ → E) (z : Parameters) := f z.2 z.1

/-- All spatial derivatives are jointly of class C^j. -/
def Rows (a b : ℝ) (j : ℕ) (f : ℝ → ℝ → E) :=
  Strip.Layers j (strip a b) (rowsOf f)

theorem Rows.layer (h : Rows a b j f) : Strip.Layers j (strip a b) (rowsOf f) := h

theorem Rows.joint (h : Rows a b j f) (e : t ∈ Ioo a b) (x : ℝ) :
    ContDiffAt ℝ j (rowsOf f) (x,t) :=
  h.layer.base.contDiffAt (open_strip.mem_nhds ⟨mem_univ _,e⟩)

theorem Rows.space (h : Rows a b j f) (e : t ∈ Ioo a b) :
    Continuous (f t) :=
  continuous_iff_continuousAt.mpr fun x => (h.joint e x).continuousAt.comp
    (f:=fun y => (y,t)) (continuousAt_id.prodMk continuousAt_const)

theorem Rows.partial (h : Rows a b j f) : Rows a b j (fun t => deriv (f t)) :=
  h.layer.shift

theorem Rows.congr (h : Rows a b j f) (e : ∀ t ∈ Ioo a b, ∀ x, g t x = f t x) :
    Rows a b j g :=
  h.layer.congr open_strip (fun _ k => e _ k.2 _)

theorem Rows.pair (h : Rows a b j f) (d : Rows a b j u) :
    Rows a b j (fun t x => (f t x,u t x)) := h.layer.pair d.layer open_strip

theorem Rows.map (h : Rows a b j f) (G : E → F)
    (d : ∀ t ∈ Ioo a b, ∀ x, ContDiffAt ℝ ∞ G (f t x)) :
    Rows a b j (fun t x => G (f t x)) := h.layer.map open_strip G fun _ y => d _ y.2 _

theorem Rows.const (x : E) : Rows a b j (fun _ _ => x) :=
  Strip.constant _ open_strip x

theorem Rows.at_point (h : Rows a b j f) (r : ℝ) :
    Rows a b j (fun t _ => f t r) := by
  apply Strip.Layers.prepend (g:=fun _ => 0) open_strip _ _ (Strip.constant _ open_strip _)
  · intro z p
    exact ((h.joint p.2 r).comp (f:=fun y : Parameters => (r,y.2)) z
      (contDiffAt_const.prodMk contDiffAt_snd)).contDiffWithinAt
  exact fun z _ => hasDerivAt_const z.1 (f z.2 r)

theorem Rows.add (h : Rows a b j f) (d : Rows a b j g) :
    Rows a b j (fun t x => f t x + g t x) :=
  (h.pair d).map (fun y => y.1 + y.2) (fun _ _ _ => contDiffAt_fst.add contDiffAt_snd)

theorem Rows.sub (h : Rows a b j f) (d : Rows a b j g) :
    Rows a b j (fun t x => f t x - g t x) :=
  (h.pair d).map (fun y => y.1 - y.2) (fun _ _ _ => contDiffAt_fst.sub contDiffAt_snd)

end

/-! ## Moving-endpoint spatial primitives on an open time strip -/

section
open Junction Modulation Reconstruction
variable {a b c t s x y z r m κ : ℝ} {X V Y Z : ℝ → ℝ → ℂ} {γ η : ℝ → ℂ}
  {l : a ≤ b} {J : Set ℝ}

open Wiener Evolution
variable {τ : Icc a b}

open ArcGauge
variable {i j : ℕ}


open Departure
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : ℝ → ℝ → E} {u : ℝ → ℝ → F} {z : Parameters}

theorem local_time (p : t ∈ Ioo a b) :
    ∃ l r : ℝ, ∃ q : ℝ → ℝ, l < t ∧ t < r ∧ ContDiff ℝ ∞ q ∧
      (∀ s, q s ∈ Ioo a b) ∧ ∀ s ∈ Icc l r, q s = s := by
  let δ := min (t-a) (b-t)/4
  have u : 0 < δ := div_pos (lt_min (sub_pos.mpr p.1) (sub_pos.mpr p.2)) (by norm_num)
  have m : a < t-δ-δ := by
    unfold δ
    linarith [min_le_left (t-a) (b-t),p.1]
  have k : t+δ+δ < b := by
    unfold δ
    linarith [min_le_right (t-a) (b-t),p.2]
  refine ⟨t-δ,t+δ,PhaseLinear.restrictTime (t-δ) (t+δ) δ,
    sub_lt_self _ u,lt_add_of_pos_right _ u,PhaseLinear.restrict_smooth _ _ _,?_,
    fun _ h => PhaseLinear.restrict_eq u h⟩
  intro s
  have v := PhaseLinear.restrict_mem (a:=t-δ) (b:=t+δ) u (by linarith) s
  exact ⟨m.trans_le v.1,v.2.trans_lt k⟩

theorem Rows.integral [CompleteSpace E] (h : Rows a b j f) :
    Rows a b j (fun t x => ∫ y in (0:ℝ)..x, f t y) := by
  apply Strip.Layers.prepend (g:=rowsOf f) open_strip _ _ h.layer
  · intro z p
    obtain ⟨l,r,q,L,R,c,m,k⟩ := local_time p.2
    let G (u : Parameters × ℝ) := f (q u.1.2) u.2
    have v : ContDiff ℝ j G := by
      rw [contDiff_iff_contDiffAt]
      intro y
      have w : ContDiff ℝ j (fun u : Parameters × ℝ => (u.2,q u.1.2)) :=
        contDiff_snd.prodMk ((contDiff_infty.mp c j).comp (contDiff_snd.comp contDiff_fst))
      exact (h.joint (m y.1.2) y.2).comp
        (f:=fun u : Parameters × ℝ => (u.2,q u.1.2)) y w.contDiffAt
    apply ContDiffAt.contDiffWithinAt
    apply (finite_integral v (contDiff_const (c:=0)) contDiff_fst).contDiffAt.congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.preimage_mem_nhds (Icc_mem_nhds L R)] with y e
    change (∫ x in (0:ℝ)..y.1, f y.2 x) = ∫ x in (0:ℝ)..y.1, f (q y.2) x
    rw [k _ e]
  intro z p
  exact ((h.space p.2).integral_hasStrictDerivAt 0 z.1).hasDerivAt

end

end Smoothing

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.Smoothing.finite_integral
#print axioms MigrationGeometry.Carrier.Smoothing.Rows.partial
#print axioms MigrationGeometry.Carrier.Smoothing.Rows.at_point
#print axioms MigrationGeometry.Carrier.Smoothing.Rows.integral
#print axioms MigrationGeometry.Carrier.Smoothing.local_time
