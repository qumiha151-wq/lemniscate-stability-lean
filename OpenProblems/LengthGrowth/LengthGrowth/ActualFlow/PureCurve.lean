import LengthGrowth.ActualFlow.LoopOutcome

/-! A pure normal evolution on the real lift of a circle of period 4.
The speed can depend on the parameter. Both arclength derivatives of
curvature are recorded directly, without reference to the gauge. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Quarter Matching
open Edge Corrector

variable {a T : ℝ} {n : ℕ} {i j k m : Bool} {f g : ℝ → ℝ → ℝ}

variable {W : ℝ → Fin 5 → ℝ → ℝ} {Q : ℝ → ℝ → ℝ} {R ω₀ : ℝ} {l : ℝ → ℝ}

variable {t z : ℝ}
open scoped ContDiff

structure FreeLoop (X Y θ K P S V : ℝ → ℝ → ℝ) : Prop where
  closed : ∀ t, 0 ≤ t → Function.Periodic (X t) 4 ∧ Function.Periodic (Y t) 4
  zero_turn : ∀ t, 0 ≤ t → Function.Periodic (θ t) 4
  smooth : ∀ t, 0 ≤ t → ContDiff ℝ ∞ (X t) ∧ ContDiff ℝ ∞ (Y t) ∧
    ContDiff ℝ ∞ (θ t) ∧ ContDiff ℝ ∞ (K t)
  immersed : ∀ t, 0 ≤ t → ∀ u, 0 < V t u
  tangent : ∀ t, 0 ≤ t → ∀ u,
    HasDerivAt (X t) (V t u * Real.cos (θ t u)) u ∧
    HasDerivAt (Y t) (V t u * Real.sin (θ t u)) u
  curvature : ∀ t, 0 ≤ t → ∀ u, HasDerivAt (θ t) (V t u * K t u) u
  first : ∀ t, 0 ≤ t → ∀ u, HasDerivAt (K t) (V t u * P t u) u
  second : ∀ t, 0 ≤ t → ∀ u, HasDerivAt (P t) (V t u * S t u) u
  velocity : ∀ t, 0 ≤ t → ∀ u,
    HasDerivAt (fun r => X r u) ((S t u + (K t u)^3/2) * Real.sin (θ t u)) t ∧
    HasDerivAt (fun r => Y r u) (-(S t u + (K t u)^3/2) * Real.cos (θ t u)) t

def relabel (F Z : ℝ → ℝ → ℝ) (t u : ℝ) := F t (Z t u)
def relSpeed (v : ℝ → ℝ) (Z : ℝ → ℝ → ℝ) (t u : ℝ) := v t * deriv (Z t) u
def relFirst (v : ℝ → ℝ) (K Z : ℝ → ℝ → ℝ) (t u : ℝ) := (v t)⁻¹ * deriv (K t) (Z t u)
def relSecond (v : ℝ → ℝ) (K Z : ℝ → ℝ → ℝ) (t u : ℝ) :=
  (v t)⁻¹^2 * iteratedDeriv 2 (K t) (Z t u)

structure Labels (Z : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ t, 0 ≤ t → ContDiff ℝ ∞ (Z t)
  pos : ∀ t, 0 ≤ t → ∀ u, 0 < deriv (Z t) u
  shift : ∀ t, 0 ≤ t → ∀ u, Z t (u+4) = Z t u + 4

variable {X Y θ K A Z : ℝ → ℝ → ℝ} {v : ℝ → ℝ}
theorem Labels.derivative (h : Labels Z) (ht : 0 ≤ t) (u : ℝ) :
    HasDerivAt (Z t) (deriv (Z t) u) u :=
  ((h.smooth t ht).differentiable (by simp) u).hasDerivAt

theorem Labels.wrap (h : Labels Z) (ht : 0 ≤ t) (hx : Function.Periodic (X t) 4) :
    Function.Periodic (relabel X Z t) 4 := by
  intro u
  rw [relabel,h.shift t ht,hx (Z t u),relabel]

theorem FreeLoop.speed {P S V : ℝ → ℝ → ℝ} (h : FreeLoop X Y θ K P S V)
    (ht : 0 ≤ t) (u : ℝ) :
    Real.sqrt ((deriv (X t) u)^2 + (deriv (Y t) u)^2) = V t u := by
  obtain ⟨hx,hy⟩ := h.tangent t ht u
  rw [hx.deriv,hy.deriv,mul_pow,mul_pow,← mul_add,Real.cos_sq_add_sin_sq,mul_one,
    Real.sqrt_sq (h.immersed t ht u).le]

theorem Labels.length {P S : ℝ → ℝ → ℝ} (h : Labels Z)
    (hf : FreeLoop X Y θ K P S (relSpeed v Z)) (ht : 0 ≤ t) :
    planeLength (X t) (Y t) = 4 * v t := by
  unfold planeLength
  simp_rw [hf.speed ht,relSpeed]
  have hc : Continuous (deriv (Z t)) := (contDiff_infty_iff_deriv.mp (h.smooth t ht)).2.continuous
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => h.derivative ht u)
      (hc.intervalIntegrable 0 4)]
  have he := h.shift t ht 0
  rw [zero_add] at he
  rw [he]
  ring


end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.Labels.length
