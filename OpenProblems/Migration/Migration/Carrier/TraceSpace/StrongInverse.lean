import Migration.Carrier.TraceSpace.IntegratedResidual

/-! # A uniform fourth-order right inverse controlling the trace from the integrated forcing -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TraceSpace

section
open Evolution Wiener Reconstruction Comparison Damped
variable {a b d L ξ t H M K A B D : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}
variable {c w : Wiener.Field a b} {l : a ≤ b}

open Damped.Stage
variable (h : Multiplier l N j d c w K) (n : 0 < N) (hd : 0 < d) (bL : 1 ≤ L)
  (z : Cap N j (c^k) (1/4)) (s : 4*budget K k ≤ L)

structure TimeControl (N : ℤ) (j : ℕ) (L : ℝ) (T : Action a b) (B H : ℝ) : Prop where
  bound : ∀ {f M}, Mass N j f M → Integrated N j L (T f) (B*M) ∧ Cap N j (T f) (H*M)
  difference : ∀ {f g M A D}, Cap N j f M → Cap N j g A → Mass N j (f-g) D →
    Integrated N j L (T f-T g) (B*D) ∧ Cap N j (T f-T g) (H*D)

include h n hd bL z s
theorem trial_control (p : Cap N j u A)
    (t : Mass N j (u-residualMap l N d L c w k u) M) :
    Integrated N j L (trial l N d L c w k u).value (2*budget K k*M) ∧
    Cap N j (trial l N d L c w k u).value (2*budget K k*d*M) := by
  have q := trial_mass h n hd bL (corrected_mass h n hd bL z s p t) k
  rw [show 2*budget K k*M = budget K k*(2*M) by ring,
    show 2*budget K k*d*M = budget K k*(d*(2*M)) by ring]
  exact ⟨q.derivatives,q.trace⟩

theorem simultaneous :
    ∃ T : Action a b, Inverse l N j d L (1-c) T (2*budget K k) ∧
      TimeControl N j L T (2*budget K k) (2*budget K k*d) := by
  obtain ⟨F,o⟩ := source_selector h n hd bL z s
  refine ⟨fun f => (trial l N d L c w k (F f)).value,⟨?_,?_,?_⟩,?_,?_⟩
  · intro f M p
    have x := trial_equation h n hd bL (o p).1 k
    rwa [(o p).2] at x
  · intro f M p
    rw [show 2*budget K k*M = budget K k*(2*M) by ring]
    exact (trial_spec h n hd bL (o p).1 k).2.derivatives
  · intro f g M H D p q t
    have q₀ := forcing_difference h n hd bL z s (o p).1 (o q).1 (D:=D)
    rw [(o p).2,(o q).2] at q₀
    have r := (trial_spec h n hd bL (q₀ t) k).2.derivatives
    rw [trial_sub h n hd bL (o p).1 (o q).1] at r
    rw [show 2*budget K k*D = budget K k*(2*D) by ring]
    exact r
  · intro f M t
    obtain ⟨_,p⟩ := finite_cap t
    exact trial_control h n hd bL z s (o p).1 (by rw [(o p).2]; exact t)
  intro f g M H D p q t
  have v := trial_control h n hd bL z s ((o p).1.sub (o q).1) (M:=D)
  rw [residual_sub h n hd bL (o p).1 (o q).1,
    sub_sub_sub_comm,(o p).2,(o q).2,trial_sub h n hd bL (o p).1 (o q).1] at v
  exact v t

end

/-! ## Return to the physical time scale -/

section
open Evolution Wiener Reconstruction Comparison Damped
variable {a b d L ξ t H M K A B D : ℝ} {N m : ℤ} {i j k : ℕ}
variable {f g u v : Wiener.Field a b}
variable {c w : Wiener.Field a b} {l : a ≤ b}

variable {T : Action a b} {μ : ℝ}

theorem scale_mass (h : 0 < d) (p : Mass N j f M) :
    Mass N j ((d:ℂ)⁻¹ • f) (d⁻¹*M) := by
  have t := p.smul (d:ℂ)⁻¹
  rwa [norm_inv,Complex.norm_of_nonneg h.le] at t

theorem TimeControl.physical (h : 0 < d) (z : TimeControl N j L T B H) :
    TimeControl N j L (fun f => T ((d:ℂ)⁻¹ • f)) (B*d⁻¹) (H*d⁻¹) := by
  constructor
  · intro f M p
    rw [mul_assoc,mul_assoc H]
    exact z.bound (scale_mass h p)
  intro f g M A D p q t
  have u := scale_mass h t
  rw [smul_sub] at u
  rw [mul_assoc,mul_assoc H]
  exact z.difference (scale_source h p) (scale_source h q) u

structure StrongSolve (l : a ≤ b) (N : ℤ) (j : ℕ) (L μ : ℝ) (c : Wiener.Field a b)
    (T : Action a b) (B H : ℝ) : Prop extends LinearSolve l N j L μ c T B where
  timeControl : TimeControl N j L T B H

open Damped.Stage
variable {S : ℝ} {α : Site → ℝ}

def StrongInverse (S : ℝ) (j : ℕ) (α : Site → ℝ) : Prop :=
  ∃ d B H R, 0 < d ∧ 0 ≤ B ∧ 0 ≤ H ∧ 1 ≤ R ∧ ∀ L ≥ R, ∀ {a b : ℝ} (l : a ≤ b),
    Icc a b ⊆ Icc 0 S → ∀ {N : ℤ}, 0 < N →
      ∃ T, StrongSolve l N j L (d*L^4) (material α N) T B H

theorem strong_inverse (h : Smooth α) (v : ∀ q : Site, q.1 ∈ Icc 0 S → 0 < α q)
    (j : ℕ) : StrongInverse S j α := by
  obtain ⟨d,K,k,p,z,_,y⟩ := common_coefficients h v j
  have x := budget_nn z k
  refine ⟨d,2*budget K k*d⁻¹,2*budget K k*d*d⁻¹,max 1 (4*budget K k),p,
    by positivity,by positivity,le_max_left _ _,?_⟩
  intro L i a b l s N n
  obtain ⟨c,w,e,m,t⟩ := y l s n
  obtain ⟨T,o,r⟩ := simultaneous m n p ((le_max_left _ _).trans i) t
    ((le_max_right _ _).trans i)
  rw [e] at o
  exact ⟨_,o.physical p,r.physical p⟩

end

end TraceSpace

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TraceSpace.simultaneous
#print axioms MigrationGeometry.Carrier.TraceSpace.strong_inverse
