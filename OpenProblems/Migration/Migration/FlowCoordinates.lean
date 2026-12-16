import Migration.FlowGraph

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff RealInnerProductSpace
open MigrationGeometry.Wave
namespace MigrationGeometry.Chart
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

namespace Graph
variable {c : Clock} {l : Label} (p : Graph c l) (t q : ℝ)

/-- This form is also valid at the two turns. -/
def Law : Prop :=
  p.C t q * Real.sin q = (p.B t q - c.α t) * Real.cos q ∧
  p.V t q = -c.α t * p.y t q - p.B t q * p.J t q + p.C t q * p.z t q

theorem algebra :
    p.Y t q + c.α t • p.X t q - l.β t q • p.R t q =
      -(p.d t q • deriv (p.F t) q) ↔ p.Law t q := by
  rw [(p.df t q).deriv,Complex.ext_iff]
  simp only [X,Y,R,S,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.neg_re,Complex.neg_im,Law,C,B,L]
  constructor <;> rintro ⟨h,j⟩ <;> constructor
  all_goals linarith only [h,j]

theorem original {Z : ℝ → ℝ → ℂ} {V H : ℝ → ℂ} (h : Slice c l Z t V H)
    (rep : ∀ᶠ u in 𝓝 t, pull c l Z u = p.X u) :
    V (l.a t q) = -((‖P c Z t (l.a t q)‖^2)⁻¹ • H (l.a t q)) ↔ p.Law t q := by
  have e : pull c l Z t = p.X t := rep.self_of_nhds
  have w : G c l Z t = p.R t := by
    funext s
    rw [G,e,(p.dx t s).deriv]
  have b : D c l Z t = p.d t := by
    funext s
    rw [D,w,← p.value]
  have m : W c l Z t = p.F t := by
    funext s
    rw [W,b,w,F]
  have dy := (p.time t q).congr_of_eventuallyEq
    (show (fun r => pull c l Z r q) =ᶠ[𝓝 t] (fun r => p.X r q) from
      rep.mono (fun _ he => congrFun he q))
  rw [h.law,dy.deriv,e,w,b,m,p.algebra]

theorem flux (h : p.Law t q) :
    HasDerivAt (p.U t) (2*Real.sin q^2*l.β t q) q := by
  convert ((Real.hasDerivAt_sin q).pow 2).mul ((p.db t q).sub_const (c.α t)) using 1 <;> try rfl
  have s := h.1
  unfold C at s
  norm_num
  linear_combination 2 * Real.sin q * s

theorem mass_velocity (h : p.Law t q) (n : Real.sin q ≠ 0) :
    deriv (fun r => l.a r q) t =
      p.d t q * (1+p.z t q^2/Real.sin q^2) * deriv (p.U t) q / 2 := by
  rw [(l.time t q).deriv,(p.flux t q h).deriv,p.mass]
  field_simp

theorem interior (h : p.Law t q) (n : Real.sin q ≠ 0) :
    l.β t q = p.L t q / 2 + (p.B t q-c.α t) * Real.cos q/Real.sin q := by
  rw [← h.1,mul_div_cancel_right₀ _ n]
  unfold C
  ring

end Graph

end MigrationGeometry.Chart
#print axioms MigrationGeometry.Chart.Graph.original
#print axioms MigrationGeometry.Chart.Graph.flux
#print axioms MigrationGeometry.Chart.Graph.mass_velocity
